module

public import ClearTotal

/-!
Linear equivalence between the finite-denominator direct limit and
augmented homology on the actual two charts and their intersection.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)
variable (A : Type) [CommRing A] [Algebra A R]
  [Module A T] [Module A P] [Module A L]
  [IsScalarTower A R T] [IsScalarTower A R P] [IsScalarTower A R L]

def fractions : K.Supported x y A →ₗ[A] K.Total x y :=
  Module.DirectLimit.lift A ℕ _ _ (fun i => (K.toTotal x y i).restrictScalars A) (by
    intro i j h z
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg (fun t => Submodule.Quotient.mk (p:=K.totalBounds x y) t) (K.compat x y i j h w))

theorem fractions_value (n : ℕ) (z : K.cycles (x^n) (y^n)) :
    K.fractions x y A (K.into x y A n (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk (K.numerator x y n z) := by
  unfold fractions into
  rw [Module.DirectLimit.lift_of]
  rfl

theorem fractions_injective : Function.Injective (K.fractions x y A) := by
  let := Module.addCommMonoidToAddCommGroup A (M:=K.Supported x y A)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨i,t,rfl⟩ := K.representative x y A z
  rw [fractions_value,Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨k,hk⟩ := K.clear_boundary x y (n:=i) (t:=t.val.1)
    (u:=t.val.2.1) (v:=t.val.2.2.1) (w:=t.val.2.2.2) hz
  let h : i ≤ i+k := Nat.le_add_right i k
  have he : K.advance x y A i (i+k) h (Submodule.Quotient.mk t) = 0 := by
    change K.step x y i (i+k) h (Submodule.Quotient.mk t) = 0
    rw [step_mk,Submodule.Quotient.mk_eq_zero]
    change K.Boundary _ _ _ _ _ _
    simp only [transition,LinearMap.coe_mk,AddHom.coe_mk,nextPair_det,Nat.add_sub_cancel_left]
    simpa [nextPair] using hk
  unfold into
  rw [← Module.DirectLimit.of_f (hij:=h),he,map_zero]

theorem fractions_surjective : Function.Surjective (K.fractions x y A) := by
  intro z
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨n,w,rfl⟩ := K.total_rep x y t
  exact ⟨K.into x y A n (Submodule.Quotient.mk w),K.fractions_value x y A n w⟩

def totalEquiv : K.Supported x y A ≃ₗ[A] K.Total x y :=
  LinearEquiv.ofBijective _ ⟨K.fractions_injective x y A,K.fractions_surjective x y A⟩

end Support.Low
end
