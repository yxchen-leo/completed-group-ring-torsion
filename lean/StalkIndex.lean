module

public import PuncturedPoints
public import LineGenerator

/-!
An explicit bijection from the rational p-adic lines met by the lattice to
the punctured line primes. The words at a prime form exactly its line subgroup.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module Support
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
open IntegralLines

abbrev Met := {l : Lines p // ∃ x : U e l, e x.val ≠ 0}

theorem in_line_of_det {l : Lines p} {u v : D × D} (hu : u ≠ 0)
    (hl : inc p u ∈ l.val) (h : area u v = 0) : inc p v ∈ l.val := by
  have hc : ∃ s t : D, s ≠ 0 ∧ s • v = t • u := by
    have he : u.1 * v.2 = v.1 * u.2 := by unfold area at h; exact (sub_eq_zero.mp h).trans (mul_comm _ _)
    by_cases h₁ : u.1 = 0
    · have h₂ : u.2 ≠ 0 := fun hh => hu (Prod.ext h₁ hh)
      refine ⟨_,v.2,h₂,Prod.ext ?_ (mul_comm _ _)⟩
      change u.2 * v.1 = v.2 * u.1
      rw [mul_comm,← he,mul_comm]
    · exact ⟨_,v.1,h₁,Prod.ext (mul_comm _ _) he⟩
  obtain ⟨s,t,hs,he⟩ := hc
  have hs' : algebraMap D (Padic p) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr hs
  rw [← l.val.smul_mem_iff hs',← inc_smul,he,inc_smul]
  exact l.val.smul_mem _ hl

theorem point_characterization (l : Met e) :
    ∃! J : (linePoints e).set, ∀ x : G, direction (e x) ∈ J.val ↔ x ∈ U e l.val := by
  obtain ⟨u,hu,h⟩ := integral_generator e l.val l.property
  obtain ⟨J,hJ,hj⟩ := word_point e hu
  refine ⟨J,?_,fun K hk => hj K ((hk u.val).mpr u.property)⟩
  intro x
  constructor
  · intro hx
    rw [on_line]
    exact in_line_of_det hu ((on_line e _ _).mp u.property) (point_area e J hJ hx)
  · intro hx
    obtain ⟨s,hs⟩ := h ⟨x,hx⟩
    change e x = s • e u.val at hs
    rw [hs];exact J.val.mem_of_dvd (direction_dvd _ _) hJ

def point (l : Met e) : (linePoints e).set := (point_characterization e l).exists.choose

theorem point_spec (l : Met e) (x : G) :
    direction (e x) ∈ (point e l).val ↔ x ∈ U e l.val :=
  (point_characterization e l).exists.choose_spec x

def indexPoints : Met e ≃ (linePoints e).set :=
  Equiv.ofBijective (point e) (by
    constructor
    · intro l m he
      obtain ⟨x,hx⟩ := l.property
      have hm : x.val ∈ U e m.val := by
        rw [← point_spec,← he,point_spec]; exact x.property
      apply Subtype.ext
      apply Subtype.ext
      exact (line_span hx ((on_line e _ _).mp x.property)).symm.trans
        (line_span hx ((on_line e _ _).mp hm))
    · intro J
      obtain ⟨P,_,_,⟨x,hx,he⟩,hj⟩ := J.property
      let l := generated (e x) hx
      have hl : x ∈ U e l := (on_line e _ _).mpr (Submodule.mem_span_singleton_self _)
      let m : Met e := ⟨l,⟨x,hl⟩,hx⟩
      exact ⟨m,same_point e hx ((point_spec e m x).mpr hl) (by rw [hj];exact he)⟩)

theorem met_iff (he : Function.Injective e) (l : Lines p) :
    (∃ x : U e l, e x.val ≠ 0) ↔ U e l ≠ ⊥ := by
  constructor
  · rintro ⟨x,hx⟩ h
    have hx' : x.val ∈ (⊥ : Submodule ℤ G) := h.le x.property
    simp only [Submodule.mem_bot] at hx'
    exact hx (by rw [hx', map_zero])
  · intro h
    by_contra! hn
    apply h
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact he ((hn ⟨x,hx⟩).trans (map_zero e).symm)

end PlaneDiagonal
end
