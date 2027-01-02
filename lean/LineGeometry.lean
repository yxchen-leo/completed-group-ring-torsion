module

public import GraphCharacters
public import LatticeBasis
public import LineComparison

/-!
Primes on a graph. The adapted basis comes from an integral
splitting of the transverse character map, with a least-valuation
member of a kernel basis distinguished. This treats every punctured
prime where two characters coincide.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module DiagonalRegular

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "U" => PadicInt p × PadicInt p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "χ" => reduced p (letters e)

theorem transverse_zero {i : Bool} {s : D} {x : G} :
    transverseMap e i s x = 0 ↔ e x = component p i (e x) • graph i s := by
  change slope i s (e x) = 0 ↔ _
  constructor
  · intro he
    have h := split_graph i s (e x)
    rw [he,zero_smul,add_zero] at h
    exact h
  intro h
  have hc : slope i s (graph i s) = 0 := by
    cases i <;> simp [slope,component,graph,coordAxis]
  rw [h,map_smul,hc,smul_zero]

theorem transverse_scalar (he : Function.Injective e) {x : G} {i : Bool} {s : D}
    (hx : x ≠ 0) (h : transverseMap e i s x = 0) : component p i (e x) ≠ 0 := by
  intro hh
  have he' := (transverse_zero e).mp h
  rw [hh,zero_smul] at he'
  exact hx (he (he'.trans (map_zero e).symm))

theorem normalized (he : Function.Injective e) {α γ : G} {i : Bool} {s : D}
    (ha : α ≠ 0) (hα : transverseMap e i s α = 0) (hγ : transverseMap e i s γ = 0)
    (hl : (component p i (e α)).valuation ≤ (component p i (e γ)).valuation) :
    ∃ t : D, e γ = t • e α := by
  obtain ⟨t,ht⟩ := valuation_divides (transverse_scalar e he ha hα) hl
  exact ⟨t,((transverse_zero e).mp hγ).trans (by rw [ht,
    mul_comm _ t, mul_smul,← (transverse_zero e).mp hα])⟩

theorem direction_kernel (x : G) {i : Bool} {s r : D} (hx : e x = r • graph i s) :
    transverseMap e i s x = 0 := by
  rw [transverse_zero,hx,map_smul,axis_one,smul_eq_mul,mul_one]

theorem line_of_graph [Module.Finite ℤ G] [Free ℤ G] (he : Function.Injective e)
    {P : Ideal S} [P.IsPrime] (hs : ∃ i : Bool, X i ∉ P) {i : Bool} {s : D}
    (h : special (graph i s) ∈ P) {x : G} (hx : x ≠ 0) (hk : transverseMap e i s x = 0) :
    LineAt e P := by
  let f := transverseMap e i s
  obtain ⟨L,K,_,_,c,hl,_,hc⟩ := separated_basis f hx hk
  obtain ⟨T,_,b,hb,hk',j,hj,hm⟩ :=
    distinguish f c hl hc (fun l => (component p i (e (c (.inr l)))).valuation)
  have hne := b.ne_zero (.inr none)
  have he' : e (b (.inr none)) ≠ 0 := fun hh => hne (he (hh.trans (map_zero _).symm))
  refine ⟨i,s,graph_prime hs h,special_nonzero (graph_ne i s),L,T,inferInstance,inferInstance,
    b,he',?_,?_,reduced_ne_one e he',independent_off e P hs h (b ∘ Sum.inl) hb⟩
  · rw [(transverse_zero e).mp (hk' none)]
    exact direction_dvd _ _
  intro l
  obtain ⟨u,hu,hval⟩ := hm (some l)
  exact normalized e he hne (hk' none) (hk' _) (by rw [hj,hu];exact hval)

theorem line_if_contains [Module.Finite ℤ G] [Free ℤ G] (he : Function.Injective e)
    {P : Ideal S} [hp : P.IsPrime] (hs : ∃ i : Bool, X i ∉ P)
    {x : G} (hx : x ≠ 0) (h : special (e x) ∈ P) :
    LineAt e P := by
  have hne : e x ≠ 0 := fun hh => hx (he (hh.trans (map_zero _).symm))
  obtain ⟨i,r,a,ha,he'⟩ := factor_graph hne
  rw [he'] at h
  obtain ⟨t,ht⟩ := special_pow_dvd (graph i r) ha
  exact line_of_graph e he hs (hp.mem_of_pow_mem _ (ht.symm ▸ P.mul_mem_right t h))
    hx (direction_kernel e x he')

def curveChars (P : Ideal S) : Multiplicative G →* (S ⧸ P) :=
  (Ideal.Quotient.mk P).toMonoidHom.comp χ

theorem line_if_identified [Module.Finite ℤ G] [Free ℤ G] (he : Function.Injective e)
    {P : Ideal S} [P.IsPrime] (hs : ∃ i : Bool, X i ∉ P)
    (h : ¬ Function.Injective (curveChars e P)) : LineAt e P := by
  obtain ⟨u,v,hu,hv⟩ := Function.not_injective_iff.mp h
  have hh := congrArg (fun t => t * curveChars e P v⁻¹) hu
  simp only [← map_mul,mul_inv_cancel,map_one] at hh
  let x := (u*v⁻¹).toAdd
  have hx : x ≠ 0 := fun h₀ => hv (mul_inv_eq_one.mp (show u*v⁻¹ = 1 from h₀))
  apply line_if_contains e he hs hx
  rw [special,direction,map_sub,map_one,← Ideal.Quotient.eq_zero_iff_mem,map_sub,
    map_one,sub_eq_zero]
  exact hh

variable {I : Type} [Fintype I] [LinearOrder I] (b : Basis (Bool ⊕ I) ℤ G)
open SeriesLocal PlaneAlgebra PlaneTorsion
open scoped TensorProduct

/-- The only geometry still used here is the estimate on curves where
the group of characters remains faithful. -/
def CurveEstimate : Prop :=
  ∀ (P : Ideal S) [P.IsPrime], (∃ i : Bool, X i ∉ P) → Function.Injective (curveChars e P) →
    Almost k (curveChars e P ∘ Multiplicative.ofAdd ∘ b)

omit [Fintype I] [LinearOrder I] in
theorem axes_letters (hb : ∀ i : Bool, e (b (.inl i)) = coordAxis p i) (i : Bool) :
    letters e (Multiplicative.ofAdd (b (.inl i))) = 1 + X i := by
  rw [letters_apply,hb,unit_axis]

local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "d" => form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b))

theorem via_curves (he : Function.Injective e)
    (hb : ∀ i : Bool, e (b (.inl i)) = coordAxis p i) (hc : CurveEstimate e b) :
    Nonempty ((PrincipalParts.Plane D ⊗[D] tor D ((⋀[D]^2 (I → D)) ⧸ lineSpan e b)) ≃ₗ[A]
      tor A (E ⧸ (d).range)) := by
  let : Free ℤ G := Free.of_basis b
  let : Module.Finite ℤ G := Module.Finite.of_basis b
  refine with_geometry (axes_letters e b hb) (independent_chars e he b) ?_
  intro P _ hs ht
  exact line_if_identified e he hs (fun h => ht (hc P hs h))

end PlaneDiagonal
end
