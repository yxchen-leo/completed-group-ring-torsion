module

public import FullNaturality
public import FullLatticeComparison
public import FullCoefficients

/-!
The full comparison square at every precision. The diagonal
in the exterior module is unprojected; only the *description*
of its image uses the kernel lattice.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra IntegralLines SeriesLocal DiagonalRegular MvPowerSeries
open scoped TensorProduct
attribute [local instance] precisionAlgebra axesOrder

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
  {x y : PadicInt p × PadicInt p}
local notation "D" => PadicInt p
local notation "L" => D ⊗[ℤ] G
local notation "v" => (Multiplicative.ofAdd ∘ b)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000


include hb in
omit [LinearOrder I] in
theorem lattice_split : ∃ r : L →ₗ[D] V e, r.comp (V e).subtype = LinearMap.id :=
  ⟨(coordinates e b hb).symm.toLinearMap.comp (tail b p),
    LinearMap.ext fun w => (coordinates e b hb).symm_apply_apply w⟩

include hb in
theorem full_precision_comparison (hne : area x y ≠ 0) (a n : ℕ) :
    ∃ (r : Full D →+* Full (ZMod (p^a))) (R : FullReduction (PadicInt.toZModPow a) r),
      Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : Full D)^a} ∧
      (integral_full e b hb hne n).Preserves (reduceSeries p a) r R.left
        (R.send_form (letters e) v) (finite_full e b hb hne a n) (lattice_split e b hb) := by
  obtain ⟨r,R,hr,hk⟩ := precision_full p a
  refine ⟨r,R,hr,hk,?_⟩
  have ht := (integral_full e b hb hne n).preserves (reduceSeries p a) r R.diagonal R.left
    (R.send_form (letters e) v) (finite_full e b hb hne a n) (lattice_split e b hb)
    (reduceSeries_onto p a)
  exact ht

end PlaneDiagonal
end
