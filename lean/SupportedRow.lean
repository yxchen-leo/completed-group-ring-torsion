module

public import IntegralConnecting
public import AugmentedFace

/-!
All three exactness statements of the punctured/support row,
with a prescribed value for the connecting map. Surjectivity
of punctured lifting computes its reduction at any precision.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q F : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  [AddCommGroup F] [Module R F] (K : Low R T P L Q) (x y : R)

structure Presentation (s : ℕ → L →ₗ[R] F) (ψ : F → (T ⧸ K.d.range)) : Prop where
  reading : K.Reading x y s
  onto : ∀ a, ∃ i, ∃ z : K.cycles (x^i) (y^i), s i z.val.2.2.2 = a
  test : ∀ i (z : K.cycles (x^i) (y^i)), s i z.val.2.2.2 = 0 → z ∈ K.bounds (x^i) (y^i)
  value : ∀ i (z : K.cycles (x^i) (y^i)), ψ (s i z.val.2.2.2) = K.d.range.mkQ z.val.1

def ExactRow (s : ℕ → L →ₗ[R] F) (ψ : F → (T ⧸ K.d.range)) : Prop :=
  ∃ δ : K.OpenOne x y 0 →ₗ[R] F,
    (∀ (i : ℕ) (z : K.near x y 0 i),
      δ (K.oneAt x y 0 i (Submodule.Quotient.mk z)) = s i z.val.2.2) ∧
    Function.Exact (K.restrictOne x y) δ ∧ Function.Exact δ ψ ∧
    Function.Exact ψ (K.openRestriction x y)

namespace Presentation
variable {K x y} {s : ℕ → L →ₗ[R] F} {ψ : F → T ⧸ K.d.range} (H : K.Presentation x y s ψ)
include H

theorem exact : K.ExactRow x y s ψ :=
  ⟨H.reading.integral,H.reading.integral_value,H.reading.exact_first H.test,
    H.reading.exact_support ψ H.value H.onto,
    K.restriction_image x y (fun i z => s i z.val.2.2.2) ψ H.value H.onto⟩

theorem reduced (q : R) (hl : Function.Surjective (K.openReduce x y q)) (M : Set F)
    (hm : ∀ t, t ∈ M ↔ ψ t = 0) : K.BoundaryImage x y q (fun i => s i) M := by
  refine ⟨H.reading.delta q,H.reading.value q,fun z => ?_⟩
  rw [H.reading.image q hl]
  constructor
  · rintro ⟨i,u,v,w,hw,rfl⟩
    refine ⟨s i w,(hm _).mpr ?_,rfl⟩
    exact (H.value i ⟨(0,u,v,w),hw⟩).trans (map_zero _)
  rintro ⟨t,ht,rfl⟩
  obtain ⟨w,rfl⟩ := (H.reading.exact_support ψ H.value H.onto t).mp ((hm _).mp ht)
  obtain ⟨i,z,rfl⟩ := K.one_rep x y 0 w
  rw [H.reading.integral_value]
  exact ⟨i,_,_,_,(K.near_zero _ _ _ _).mp z.property,rfl⟩

end Presentation
end Support.Low
end
