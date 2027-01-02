module

public import PrimitiveDirections

/-!
Integral representatives for the line submodule. Projected words
record the tail of the integer coordinate vector. Every exterior
relation, with any p-adic coefficient integral on the line, is realized
at every rectangle by a divided boundary.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra PlaneKoszul SeriesLocal RingBalance MvPowerSeries Module Support

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)

local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "R" => Full (PadicInt p)
local notation "J" => Bool ⊕ I
local notation "E" => Both Bool (PadicInt p)
local notation "V" => I → PadicInt p
local notation "W" => ⋀[PadicInt p]^2 (I → PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "a" => SeriesLocal.diff (PadicInt p) (letters e) ∘ b
local notation "d" => form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b))

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 82000
set_option maxHeartbeats 400000

def tailCoords (p : ℕ) [Fact p.Prime] (x : G) : I → PadicInt p :=
  fun i => coords b (PadicInt p) x (.inr i)

def relation (α γ : G) (s : D) : V := tailCoords b p γ - s • tailCoords b p α

def relators : Set (W) :=
  {z | ∃ (α γ γ' : G) (s t : D), e α ≠ 0 ∧ e γ = s • e α ∧ e γ' = t • e α ∧
      z = wed D (relation b α γ s) (relation b α γ' t)}

def lineSpan : Submodule D (W) := Submodule.span D (relators e b)

theorem line_mem {α γ γ' : G} {s t : D} (ha : e α ≠ 0) (h : e γ = s • e α)
    (h' : e γ' = t • e α) :
    wed D (relation b α γ s) (relation b α γ' t) ∈ lineSpan e b :=
  Submodule.subset_span ⟨α,γ,γ',s,t,ha,h,h',rfl⟩

variable {e b} {F : G → (Bool ⊕ I) → Full (PadicInt p)}
  (hF : Words b (SeriesLocal.diff (PadicInt p) (letters e)) F)

include hF in
theorem records_word (x : G) :
    records ((Axes.forget (project D)).map (F x)) (tailCoords b p x) := by
  have he := hF.diagonal (diag D) (fun z => diag_ratio (letters e) _) x
  intro i
  have he' : diag D (F x (.inr i)) = coords b A x (.inr i) := congrFun he (.inr i)
  rw [Axes.forget_apply,tailCoords,← RingHom.comp_apply,show
    mu.comp (project D) = diag D from rfl,he',coords_apply,coords_apply,map_intCast]

include hF in
theorem lift_relation {α γ : G} {s : D} (he : e γ = s • e α)
    {w : A} (hw : w ∣ direction (e α)) (n : ℕ) :
    ∃ t : R, lft D A w ^ n ∣ form a (F γ - t • F α) ∧
      records ((Axes.forget (project D)).map (F γ - t • F α)) (relation b α γ s) := by
  obtain ⟨t,ht,hd⟩ := line_jet e s he w hw n
  refine ⟨t,?_,?_⟩
  · rw [map_sub,map_smul,hF.eval,hF.eval,smul_eq_mul]
    exact hd
  intro i
  rw [map_sub,Extend.smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,
    records_word hF γ i,records_word hF α i,relation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    map_sub,map_mul]
  rw [show mu (project D t) = C s from ht]

variable (hb : ∀ i : Bool, letters e (Multiplicative.ofAdd (b (.inl i))) = 1 + X i)

include hb in
theorem projected_pair {n : ℕ} {w : A} {u u' : J → R}
    (hu : lft D A w ^ n ∣ form a u) (hv : lft D A w ^ n ∣ form a u') :
    ∃ z, form a z = 0 ∧ differential (form a) (wed R u u') = lft D A w ^ n • z ∧
      d ((Axes.forget (project D)).map z) = 0 ∧
      differential d (wed E ((Axes.forget (project D)).map u)
        ((Axes.forget (project D)).map u')) =
          first D Bool w ^ n • (Axes.forget (project D)).map z := by
  obtain ⟨z,hz,he⟩ := divided_wedge (form a) hu hv
  let π := Axes.drop (project D) a (project_zero D (letters e) v hb)
  refine ⟨z,hz,he,?_,?_⟩
  · exact (π.chain z).trans (by rw [hz,map_zero])
  have h := π.commute (wed R u u')
  rw [π.wed_map,he,Extend.smul,map_pow,project_left] at h
  exact h

include hb in
theorem all_realized : lineSpan e b ≤ Submodule.span D {s | Realized d s} := by
  obtain ⟨F,hF⟩ := words b D (letters e)
  apply Submodule.span_mono
  rintro _ ⟨α,γ,γ',s,t,_,hs,ht,rfl⟩ n
  have hi := direction_corner (e α)
  rw [box,pow_one,pow_one] at hi
  obtain ⟨k,l,r,hk⟩ := raise_two (Ideal.le_radical hi) n n
  obtain ⟨u,hu,hru⟩ := lift_relation hF hs (dvd_refl _) k
  obtain ⟨u',hu',hru'⟩ := lift_relation hF ht (dvd_refl _) k
  obtain ⟨z,_,_,hz,he⟩ := projected_pair hb hu hu'
  refine ⟨_,_,_,records_wedge hru hru' n,?_,hz,he⟩
  rw [← map_pow (first D Bool) (direction (e α)),multiple_ideal]
  exact (lift_box (show direction (e α)^k ∈ box n n from
    Ideal.mem_span_pair.mpr ⟨l,r,hk.symm⟩)).1

end PlaneDiagonal
end
