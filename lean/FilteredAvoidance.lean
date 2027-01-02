module

public import UniformAvoidance
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Polynomial.Basic

/-!
The tensor avoidance lemma from the uniform base-change theorem.
The variable acts by the parameter on the second module.
-/

@[expose] public section
noncomputable section
namespace UniformAvoidance
open Polynomial TensorProduct
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000
variable (R : Type) [CommRing R] {A ι : Type} [CommRing A] [Algebra R A]
local notation "P" => Polynomial R
local notation "B" => (Polynomial R ⊗[R] A)

def factor (a : A) : B := X ⊗ₜ[R] (1:A) - (1:P) ⊗ₜ[R] a

theorem unit_diff (f : ι → A) (hf : ∀ i j, i ≠ j → IsUnit (f i - f j))
    (i j : ι) (h : i ≠ j) : IsUnit (factor R (f i) - factor R (f j)) := by
  have hu := (hf j i (Ne.symm h)).map (Algebra.TensorProduct.includeRight : A →ₐ[R] B)
  rw [factor,factor,sub_sub_sub_cancel_left]
  simpa only [map_sub,Algebra.TensorProduct.includeRight_apply] using hu

theorem noeth [IsNoetherianRing A] : IsNoetherianRing (B) := by
  let e := (polyEquivTensor R A).trans (Algebra.TensorProduct.comm R A P)
  exact isNoetherianRing_of_surjective _ _ e.toRingEquiv.toRingHom e.surjective

theorem left_mul {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    [Algebra S T] [Algebra S U] (t : T) (z : T ⊗[S] U) :
    (t ⊗ₜ[S] (1:U)) * z = t • z := by
  rw [Algebra.smul_def]
  rfl

theorem realize (a : A)
    (h : ∀ (M : Type) [AddCommGroup M] [Module P M], Regular P (factor R a) M)
    (z : A ⊗[R] A) (hz : (a ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] a) * z = 0) : z = 0 := by
  let : Algebra P A := (aeval (R:=R) a).toAlgebra
  let : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (aeval_C a r).symm)
  let e := (Algebra.TensorProduct.comm P B A).trans
    (Algebra.TensorProduct.cancelBaseChange R P P A A)
  obtain ⟨w,rfl⟩ := e.surjective z
  have he : e (factor R a ⊗ₜ[P] (1:A)) = a ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] a := by
    rw [AlgEquiv.trans_apply,Algebra.TensorProduct.comm_tmul,factor,tmul_sub,map_sub,
      Algebra.TensorProduct.cancelBaseChange_tmul,Algebra.TensorProduct.cancelBaseChange_tmul,
      one_smul,Algebra.smul_def,mul_one]
    rw [show algebraMap P A X = a from aeval_X a]
  have he' : (factor R a ⊗ₜ[P] (1:A)) * w = factor R a • w :=
    left_mul (S:=P) (factor R a) w
  rw [← he,← map_mul,he',map_eq_zero_iff _ e.injective] at hz
  rw [h A w hz,map_zero]

/-- Avoidance for the tensor difference, via the uniform limit theorem
applied to the polynomial ring. -/
theorem countable_bad [Countable R] [IsNoetherianRing A] (f : ι → A)
    (hf : ∀ i j, i ≠ j → IsUnit (f i - f j)) :
    {i | ∃ z : A ⊗[R] A, z ≠ 0 ∧ (f i ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] f i) * z = 0}.Countable := by
  let : Countable P := Function.Injective.countable
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective)
  let : IsNoetherianRing (B) := noeth R
  obtain ⟨E,hE,h⟩ := universal P (factor R ∘ f) (unit_diff R f hf)
  apply hE.mono
  rintro i ⟨z,hn,hz⟩
  exact Classical.byContradiction (fun hi => hn (realize R (f i) (h i hi) z hz))

end UniformAvoidance
end
