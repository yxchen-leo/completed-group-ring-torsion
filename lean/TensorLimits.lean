module

public import Mathlib.Algebra.Colimit.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
Scalar regularity on a base change passes to filtered direct limits.
The first application lets the generators range over all finite lists.
-/

@[expose] public section
noncomputable section
namespace UniformAvoidance
open TensorProduct Module

variable {R A M N : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

def Regular (R : Type) [CommRing R] [Algebra R A] (x : A)
    (M : Type) [AddCommMonoid M] [Module R M] :=
  ∀ z : A ⊗[R] M, x • z = 0 → z = 0

theorem commute (f : M →ₗ[R] N) (x : A) (z : A ⊗[R] M) :
    f.lTensor A (x • z) = x • f.lTensor A z := by
  induction z using TensorProduct.inductionOn with
  | tmul => rw [smul_tmul',LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,smul_tmul']
  | add _ _ h k => rw [smul_add,map_add,h,k,map_add,smul_add]

theorem equiv_regular (x : A) (e : M ≃ₗ[R] N) (h : Regular R x M) : Regular R x N := by
  intro z hz
  apply (e.symm.lTensor A).injective
  rw [map_zero]
  apply h
  change x • e.symm.toLinearMap.lTensor A z = 0
  rw [← commute,hz,map_zero]

variable {ι : Type} [DecidableEq ι] [Preorder ι] {W : ι → Type}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)] (f : ∀ i j, i ≤ j → W i →ₗ[R] W j)

theorem into_limit (i : ι) (z : A ⊗[R] W i) :
    directLimitRight f A ((DirectLimit.of R ι W f i).lTensor A z) =
      DirectLimit.of R ι (fun j => A ⊗[R] W j) (fun k j h => (f k j h).lTensor A) i z := by
  induction z using TensorProduct.inductionOn with
  | tmul => rw [LinearMap.lTensor_tmul,directLimitRight_tmul_of]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]

theorem limit_regular [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem W (f · · · ·)]
    (x : A) (h : ∀ i, Regular R x (W i)) : Regular R x (Module.DirectLimit _ f) := by
  intro z hz
  obtain ⟨i,t,ht⟩ := DirectLimit.exists_of (directLimitRight f A z)
  have he : (DirectLimit.of R ι W f i).lTensor A t = z :=
    (directLimitRight f A).injective ((into_limit f i t).trans ht)
  rw [← he,← commute] at hz
  have hh := (into_limit f i (x • t)).symm.trans ((congrArg (directLimitRight f A) hz).trans
    (map_zero _))
  obtain ⟨j,hij,hu⟩ := DirectLimit.of.zero_exact hh
  change (f i j hij).lTensor A (x • t) = 0 at hu
  rw [commute] at hu
  apply (directLimitRight f A).injective
  rw [← ht,← DirectLimit.of_f (hij:=hij),h j _ hu,map_zero,map_zero]

theorem all_modules (x : A) (h : ∀ (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M], Regular R x M) (M : Type) [AddCommGroup M] [Module R M] :
    Regular R x M := by
  classical
  let : Nonempty {P : Submodule R M // P.FG} := ⟨⟨⊥,Submodule.fg_bot⟩⟩
  apply equiv_regular x (fgSystem.equiv R M)
  apply limit_regular
  intro i
  let : Module.Finite R i.val := Module.Finite.iff_fg.mpr i.property
  exact h i.val

end UniformAvoidance
end
