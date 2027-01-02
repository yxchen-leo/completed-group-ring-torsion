module

public import IntegralLines
public import GraphCharacters

/-!
On a nonempty lattice line choose a nonzero coordinate of minimum
valuation. This works also when the entire line intersection lies in
the p-multiple of the ambient lattice.
-/

@[expose] public section

noncomputable section
namespace IntegralLines
open Module PlaneDiagonal
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "K" => ℚ_[p]
local notation "P" => (PadicInt p × PadicInt p)
local notation "Q" => (ℚ_[p] × ℚ_[p])

theorem inc_injective : Function.Injective (inc p) := by
  intro x y h
  exact Prod.ext (IsFractionRing.injective D K (congrArg Prod.fst h))
    (IsFractionRing.injective D K (congrArg Prod.snd h))

theorem inc_smul (s : D) (v : P) :
    inc p (s • v) = algebraMap D K s • inc p v := by
  exact Prod.ext (map_mul (algebraMap D K) s v.1) (map_mul (algebraMap D K) s v.2)

def generated (x : P) (h : x ≠ 0) : Lines p :=
  ⟨Submodule.span K {inc p x},finrank_span_singleton
    (fun he => h (inc_injective (he.trans (map_zero _).symm)))⟩

theorem line_span {l : Lines p} {x : P} (h : x ≠ 0) (hx : inc p x ∈ l.val) :
    Submodule.span K {inc p x} = l.val :=
  Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (l.property.trans (generated x h).property.symm).le

theorem component_injective {l : Lines p} {x : P} (hx : inc p x ∈ l.val)
    (i : Bool) (hi : component p i x ≠ 0) {v : P}
    (hv : inc p v ∈ l.val) (h : component p i v = 0) : v = 0 := by
  have hxn : x ≠ 0 := fun he => hi (by rw [he,map_zero])
  rw [← line_span hxn hx,Submodule.mem_span_singleton] at hv
  obtain ⟨a,ha⟩ := hv
  let t : Q →ₗ[K] K := if i then LinearMap.snd _ _ _ else LinearMap.fst _ _ _
  have he (y : P) : t (inc p y) = algebraMap D K (component p i y) := by cases i <;> rfl
  have hz := congrArg t ha
  rw [map_smul,he,he,h,map_zero,smul_eq_mul] at hz
  have ha₀ := (mul_eq_zero.mp hz).resolve_right
    ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hi)
  apply inc_injective
  rw [← ha,ha₀,zero_smul,map_zero]

variable {G : Type} [AddCommGroup G] (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (l : Lines p)

theorem on_line (x : G) : x ∈ U e l ↔ inc p (e x) ∈ l.val :=
  Submodule.Quotient.mk_eq_zero _

theorem integral_generator (h : ∃ x : U e l, e x.val ≠ 0) :
    ∃ α : U e l, e α.val ≠ 0 ∧ ∀ x : U e l, ∃ s : D, e x.val = s • e α.val := by
  classical
  obtain ⟨x,hx⟩ := h
  obtain ⟨i,hi⟩ : ∃ i : Bool, component p i (e x.val) ≠ 0 := by
    by_contra! hh
    exact hx (Prod.ext (hh false) (hh true))
  have hn : ∃ n : ℕ, ∃ y : U e l, component p i (e y.val) ≠ 0 ∧
      (component p i (e y.val)).valuation = n := ⟨_,x,hi,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hn
  refine ⟨a,fun h => ha (by rw [h,map_zero]),?_⟩
  intro y
  have hd : component p i (e a.val) ∣ component p i (e y.val) := by
    by_cases hz : component p i (e y.val) = 0
    · rw [hz]; exact dvd_zero _
    exact valuation_divides ha (he.trans_le (Nat.find_min' hn ⟨y,hz,rfl⟩))
  obtain ⟨s,hs⟩ := hd
  have hal := (on_line e l _).mp a.property
  refine ⟨s,sub_eq_zero.mp (component_injective hal i ha ?_ ?_)⟩
  · rw [map_sub,inc_smul]
    exact l.val.sub_mem ((on_line e l _).mp y.property) (l.val.smul_mem _ hal)
  rw [map_sub,map_smul,smul_eq_mul,hs,mul_comm,sub_self]

end IntegralLines
end
