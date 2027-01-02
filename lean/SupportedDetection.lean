module

public import SupportedLimit

/-!
A comparison criterion for complexes in which the differential
need not vanish on the thickening. It suffices to test the last
component on cycles, then identify the attainable values.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module PrincipalParts RingTheory.Sequence
open scoped TensorProduct
variable {A E T P L Q : Type} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup T] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [Module E T] [Module E P] [Module E L] [Module E Q]
  (K : Low E T P L Q) (x y : A)
local notation "l" => algebraMap A E


variable {F : Type} [AddCommGroup F] [Module A F] [Module A T] [Module A P] [Module A L]
  [IsScalarTower A E T] [IsScalarTower A E P] [IsScalarTower A E L]

structure Detects (s : ℕ → L →ₗ[A] F) : Prop where
  vanishes : ∀ (n : ℕ) (z : K.cycles (l x ^ n) (l y ^ n)),
    s n (K.top _ _ z) = 0 ↔ z ∈ K.bounds (l x ^ n) (l y ^ n)
  grows : ∀ n k w, s (n+k) ((x*y)^k • w) = s n w

namespace Detects
variable {K x y} {s : ℕ → L →ₗ[A] F} (C : K.Detects x y s)
include C

def project (n : ℕ) : K.Level (l x) (l y) n →ₗ[A] F :=
  ((K.bounds (l x ^ n) (l y ^ n)).restrictScalars A).liftQ
    ((s n).comp ((K.top _ _).restrictScalars A))
    (fun z hz => (C.vanishes n z).mpr hz)

theorem project_mk (n : ℕ) (z : K.cycles (l x ^ n) (l y ^ n)) :
    C.project n (Submodule.Quotient.mk z) =
      s n (K.top _ _ z) := rfl

theorem projects (i j : ℕ) (h : i ≤ j) (w : K.Level (l x) (l y) i) :
    C.project j (K.advance (l x) (l y) A i j h w) = C.project i w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change s (i+k) ((nextPair (l x) (l y) i (i+k) h).det • K.top _ _ z) =
    s i (K.top _ _ z)
  rw [nextPair_det,Nat.add_sub_cancel_left,← map_mul,← map_pow,
    IsScalarTower.algebraMap_smul,C.grows]

def comparison :
    K.Supported (l x) (l y) A →ₗ[A] F :=
  Module.DirectLimit.lift A ℕ _ _ (C.project) (C.projects)

theorem value (n : ℕ) (z : K.cycles (l x ^ n) (l y ^ n)) :
    C.comparison (K.into (l x) (l y) A n (Submodule.Quotient.mk z)) =
      s n (K.top _ _ z) :=
  Module.DirectLimit.lift_of (C.project) (C.projects) _

theorem inj : Function.Injective (C.comparison) := by
  let := Module.addCommMonoidToAddCommGroup A (M := K.Supported (l x) (l y) A)
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  obtain ⟨n,z,rfl⟩ := K.representative _ _ _ w
  rw [C.value,C.vanishes] at hw
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hw,map_zero]

theorem image (N : Submodule A F)
    (hi : ∀ i w, w ∈ K.thickCycles (l x ^ i) (l y ^ i) → s i w ∈ N)
    (onto : ∀ z ∈ N, ∃ i, ∃ w : K.cycles (l x ^ i) (l y ^ i), z = s i w.val.2.2.2) :
    C.comparison.range = N := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨i,w,rfl⟩ := K.representative _ _ _ v
    rw [C.value]
    exact hi _ _ ⟨_,_,w.property.2.2⟩
  intro z hz
  obtain ⟨i,w,rfl⟩ := onto z hz
  exact ⟨_,C.value i w⟩

end Detects

theorem lift_cycle {a b : E} (hm : Middle T a b) {w : L} (hw : w ∈ K.thickCycles a b) :
    ∃ z : K.cycles a b, z.val.2.2.2 = w := by
  obtain ⟨u,v,h⟩ := hw
  have hd := K.db w
  rw [h,map_sub,map_smul,map_smul,sub_eq_zero] at hd
  obtain ⟨t,hu,hv⟩ := hm _ _ hd
  exact ⟨⟨(t,u,v,w),hu,hv,h⟩,rfl⟩

end Support.Low
end
