module

public import LineGeometry
public import FaithfulCurve
public import CurveParameter

/-!
The algebraic independence estimate applies on every faithful
punctured plane curve. Together with the line calculation, this
discharges the remaining local input to the support comparison.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module DiagonalRegular
open SeriesLocal PlaneAlgebra PlaneTorsion
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  {I : Type} [Fintype I] (b : Basis (Bool ⊕ I) ℤ G)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "U" => PadicInt p × PadicInt p
local notation "S" => MvPowerSeries Bool (ZMod p)

omit [Fintype I] in
theorem faithful_axis (hb : ∀ i : Bool, e (b (.inl i)) = coordAxis p i)
    (P : Ideal S) (hf : Function.Injective (curveChars e P)) (i : Bool) : X i ∉ P := by
  intro h
  apply b.ne_zero (.inl i)
  apply Multiplicative.ofAdd.injective
  apply hf
  rw [ofAdd_zero,map_one]
  change Ideal.Quotient.mk P (residue p (letters e (Multiplicative.ofAdd (b (.inl i))))) = 1
  rw [axes_letters e b hb,map_add,map_one,residue_X,map_add,map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr h,add_zero]

theorem geometry (he : Function.Injective e)
    (hb : ∀ i : Bool, e (b (.inl i)) = coordAxis p i) : CurveEstimate e b := by
  intro P _ _ hf
  by_cases hn : P = ⊥
  · have h : Function.Injective (Ideal.Quotient.mkₐ k P) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      have hx' := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rwa [hn,Ideal.mem_bot] at hx'
    exact .inl ((independent_chars e he b).map' (f := Ideal.Quotient.mkₐ k P) h)
  let B := S ⧸ P
  let K := FractionRing B
  let i := algebraMap B K
  let _ := (i.comp (algebraMap k B)).toAlgebra
  let _ : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  let j : B →ₐ[k] K := { i with commutes' := fun _ => rfl }
  let c := i.toMonoidHom.comp (curveChars e P)
  let ψ := fun y : U => i (Ideal.Quotient.mk P (symbolUnit y))
  refine (CurveDescent.almost_map j (IsFractionRing.injective B K) _).mp ?_
  refine CurveDescent.curve_bound e ψ c ((IsFractionRing.injective B K).comp hf)
    ?_ (fun _ => rfl) (CurveDescent.plane_core p P hn (faithful_axis e b hb P hf false) K) b
  intro y n
  simp only [ψ,symbolUnit,unitSeries,ofAdd_nsmul,map_pow]

variable [LinearOrder I]
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "d" => form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b))

/-- The coordinate comparison for every embedded integral lattice with
two normalized axes. No hypothesis concerning primes, curves or ranks
of extra relations is required. -/
theorem comparison (he : Function.Injective e)
    (hb : ∀ i : Bool, e (b (.inl i)) = coordAxis p i) :
    Nonempty ((PrincipalParts.Plane D ⊗[D] tor D ((⋀[D]^2 (I → D)) ⧸ lineSpan e b)) ≃ₗ[A]
      tor A (E ⧸ (d).range)) :=
  via_curves e b he hb (geometry e b he hb)

end PlaneDiagonal
end
