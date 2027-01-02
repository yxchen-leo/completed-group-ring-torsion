module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
Stalks formed by inverting the image of a prime complement.
The acting ring need not be Noetherian or finite over the base.
-/

@[expose] public section
noncomputable section
namespace Support
variable {A R : Type} [CommRing A] [CommRing R]

/-- No two of the indicated primes specialize to each other. -/
structure Points (A : Type) [CommRing A] where
  set : Set (Ideal A)
  prime : ∀ P ∈ set, P.IsPrime
  sep : ∀ P ∈ set, ∀ Q ∈ set, P ≤ Q → P = Q

namespace Points
variable (S : Points A) (g : A →+* R) (M : Type) [AddCommGroup M] [Module R M]

abbrev atPoint (P : S.set) : Submonoid R :=
  (P.val.primeCompl (hp := S.prime P P.property)).map g

abbrev Stalk (P : S.set) := LocalizedModule (S.atPoint g P) M

def germ (P : S.set) : M →ₗ[R] S.Stalk g M P :=
  LocalizedModule.mkLinearMap (S.atPoint g P) M

def annih (m : M) : Ideal A where
  carrier := {a | g a • m = 0}
  zero_mem' := by change g 0 • m = 0; rw [map_zero, zero_smul]
  add_mem' := by
    intro a b ha hb
    change g (a+b) • m = 0
    rw [map_add, add_smul, show g a • m = 0 from ha, show g b • m = 0 from hb, add_zero]
  smul_mem' := by
    intro a b h
    change g (a*b) • m = 0
    rw [map_mul, mul_smul, show g b • m = 0 from h, smul_zero]

/-- Only the indicated primes can support elements on the principal open. -/
def On (t : A) : Prop :=
  ∀ (P : Ideal A), P.IsPrime → t ∉ P → ∀ m : M, annih g M m ≤ P → P ∈ S.set

variable {M}
theorem germ_eq_zero (P : S.set) (m : M) :
    S.germ g M P m = 0 ↔ ∃ a ∉ P.val, g a • m = 0 := by
  unfold germ
  rw [← LinearMap.mem_ker, LocalizedModule.mem_ker_mkLinearMap_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hm⟩
    exact ⟨a, ha, hm⟩
  · rintro ⟨a, ha, hm⟩
    exact ⟨_, ⟨a, ha, rfl⟩, hm⟩

theorem germ_ne (P : S.set) (m : M) :
    S.germ g M P m ≠ 0 ↔ annih g M m ≤ P.val := by
  rw [Ne, S.germ_eq_zero]
  constructor
  · intro h a ha
    exact Classical.byContradiction fun ha' => h ⟨a, ha', ha⟩
  · rintro h ⟨a, ha, hh⟩
    exact ha (h hh)

theorem fraction (P : S.set) (z : S.Stalk g M P) :
    ∃ s ∉ P.val, ∃ m : M, g s • z = S.germ g M P m := by
  obtain ⟨⟨m, ⟨r, hr⟩⟩, hm⟩ := IsLocalizedModule.surj (S.atPoint g P)
    (LocalizedModule.mkLinearMap _ M) z
  obtain ⟨a, ha, rfl⟩ := Submonoid.mem_map.mp hr
  exact ⟨a, ha, m, hm⟩

theorem cancel (P : S.set) {s : A} (hs : s ∉ P.val) :
    Function.Injective (fun z : S.Stalk g M P => g s • z) :=
  IsLocalizedModule.smul_injective (S := S.atPoint g P) (LocalizedModule.mkLinearMap (S.atPoint g P) M)
    ⟨_, ⟨s, hs, rfl⟩⟩

theorem divide (P : S.set) {s : A} (hs : s ∉ P.val) (z : S.Stalk g M P) :
    ∃ w : S.Stalk g M P, g s • w = z := by
  obtain ⟨a, ha, m, hm⟩ := S.fraction g P z
  let d : S.atPoint g P := ⟨_, ⟨a*s, (S.prime _ P.property).mul_notMem ha hs, rfl⟩⟩
  let f := LocalizedModule.mkLinearMap (S.atPoint g P) M
  refine ⟨IsLocalizedModule.mk' f m d, S.cancel g P ha ?_⟩
  dsimp only
  rw [hm, ← mul_smul, ← map_mul]
  exact IsLocalizedModule.mk'_cancel' f m d

end Points
end Support
end
