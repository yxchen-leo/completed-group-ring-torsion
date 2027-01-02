module

public import KoszulLow
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
The literal two-open Čech quotient, without regularity hypotheses.
A fraction at level n vanishes exactly when a later numerator belongs
to the corresponding two-generator ideal. The resulting universal
property works also over a coefficient ring.
-/

@[expose] public section

noncomputable section
namespace PrincipalParts
open IsLocalization.Away

variable {R : Type} [CommRing R] (x y : R)

local notation:max "A" r:max => Localization.Away r

def raw (n : ℕ) : R →ₗ[R] A x where
  toFun a := algebraMap R (A x) a * (invSelf (S := A x) x)^n
  map_add' a b := by rw [map_add,add_mul]
  map_smul' r a := by rw [smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def,mul_assoc]

theorem clear (n : ℕ) (a : R) : raw x n a * (algebraMap R (A x) x)^n =
    algebraMap R (A x) a := by
  change _ * (invSelf (S := A x) x)^n * _ = _
  rw [mul_assoc,← mul_pow,mul_comm (invSelf (S := A x) x),mul_invSelf,one_pow,mul_one]

theorem rep (z : A x) : ∃ n a, z = raw x n a := by
  obtain ⟨n,a,h⟩ := surj x z
  exact ⟨n,a,((algebraMap_isUnit x).pow n).mul_right_cancel (h.trans (clear x n a).symm)⟩

theorem shift (n k : ℕ) (a : R) : raw x (n+k) (x^k*a) = raw x n a := by
  apply ((algebraMap_isUnit x).pow (n+k)).mul_right_cancel
  rw [clear,pow_add,← mul_assoc,clear,map_mul,map_pow,mul_comm]

theorem raw_eq {n : ℕ} {a b : R} (h : raw x n a = raw x n b) :
    ∃ k : ℕ, x^k*a = x^k*b := by
  have he := (clear x n a).symm.trans ((congrArg (· * (algebraMap R (A x) x)^n) h).trans
    (clear x n b))
  obtain ⟨⟨c,k,rfl⟩,hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) (A x)).mp he
  exact ⟨k,hc⟩

theorem first (n : ℕ) (a : R) : fromX x y (raw x n a) = raw (x*y) n (y^n*a) := by
  apply ((algebraMap_isUnit (x*y)).pow n).mul_right_cancel
  rw [clear,map_mul,mul_pow,← mul_assoc]
  change awayToAwayRight x y (raw x n a) * _ * _ = _
  rw [← awayToAwayRight_eq (S := A x) x y x,← map_pow,← map_mul,clear,awayToAwayRight_eq,
    map_mul,map_pow,mul_comm (algebraMap R (A (x*y)) a)]

theorem second (n : ℕ) (a : R) : fromY x y (raw y n a) = raw (x*y) n (x^n*a) := by
  apply ((algebraMap_isUnit (x*y)).pow n).mul_right_cancel
  rw [clear,map_mul,mul_pow,mul_comm (_^n),← mul_assoc]
  change awayToAwayLeft y x (raw y n a) * _ * _ = _
  rw [← awayToAwayLeft_eq (S := A y) y x y,← map_pow,← map_mul,clear,awayToAwayLeft_eq,
    map_mul,map_pow,mul_comm (algebraMap R (A (x*y)) a)]

def atLevel (n : ℕ) : R →ₗ[R] H x y := (faces x y).mkQ.comp (raw (x*y) n)

theorem transition (n k : ℕ) (a : R) :
    atLevel x y (n+k) ((x*y)^k*a) = atLevel x y n a :=
  congrArg (faces x y).mkQ (shift _ _ _ _)

theorem represent (z : H x y) : ∃ n a, z = atLevel x y n a := by
  obtain ⟨u,rfl⟩ := (faces x y).mkQ_surjective z
  obtain ⟨n,a,rfl⟩ := rep (x*y) u
  exact ⟨n,a,rfl⟩

theorem zero_of_num (n : ℕ) {a : R} (ha : a ∈ Support.multiples R (x^n) (y^n)) :
    atLevel x y n a = 0 := by
  rcases ha with ⟨b,c,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero (faces x y)).mpr
  rw [smul_eq_mul,smul_eq_mul,map_add,← first,← second]
  exact Submodule.add_mem _ (le_sup_right (a := (fromX x y).range) ⟨_,rfl⟩)
    (le_sup_left (b := (fromY x y).range) ⟨_,rfl⟩)

theorem zero_iff (n : ℕ) (a : R) : atLevel x y n a = 0 ↔
    ∃ k : ℕ, (x*y)^k*a ∈ Support.multiples R (x^(n+k)) (y^(n+k)) := by
  refine ⟨fun h => ?_, fun ⟨k,hk⟩ => (transition x y n k a).symm.trans (zero_of_num _ _ _ hk)⟩
  have ha : raw (x*y) n a ∈ faces x y := (Submodule.Quotient.mk_eq_zero _).mp h
  rcases Submodule.mem_sup.mp ha with ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,he⟩
  obtain ⟨i,b,rfl⟩ := rep x u
  obtain ⟨j,c,rfl⟩ := rep y v
  let k := i+j
  rw [← shift x i (n+j) b,← shift y j (n+i) c,
    show i+(n+j) = n+k by unfold k; omega, show j+(n+i) = n+k by unfold k; omega,
    first,second,← map_add,← shift (x*y) n k a] at he
  obtain ⟨l,hl⟩ := raw_eq _ he
  refine ⟨k+l,y^l*(y^(n+i)*c),x^l*(x^(n+j)*b),?_⟩
  rw [pow_add (x*y),mul_comm ((x*y)^k),mul_assoc,← hl,← Nat.add_assoc n k l,smul_eq_mul,smul_eq_mul]
  rw [mul_pow,pow_add x (n+k),pow_add y (n+k)]
  ring

theorem common (z t : H x y) : ∃ n a b, z = atLevel x y n a ∧ t = atLevel x y n b := by
  obtain ⟨n,a,rfl⟩ := represent x y z
  obtain ⟨m,b,rfl⟩ := represent x y t
  exact ⟨n+m,_,_,(transition x y n m a).symm,by rw [Nat.add_comm n m]; exact
    (transition x y m n b).symm⟩

variable {x y} {M : Type} [AddCommGroup M]

structure System (x y : R) (M : Type) [AddCommGroup M] where
  f : ℕ → R →+ M
  grow : ∀ n k a, f (n+k) ((x*y)^k*a) = f n a
  vanish : ∀ n a, a ∈ Support.multiples R (x^n) (y^n) → f n a = 0

namespace System
variable (U : System x y M)

theorem respects {n m : ℕ} {a b : R} (he : atLevel x y n a = atLevel x y m b) :
    U.f n a = U.f m b := by
  rw [← transition x y n m a,← transition x y m n b,Nat.add_comm m n,
    ← sub_eq_zero,← map_sub,zero_iff] at he
  obtain ⟨k,hk⟩ := he
  have hh := U.vanish _ _ hk
  rw [U.grow,map_sub,U.grow,Nat.add_comm n m,U.grow,sub_eq_zero] at hh
  exact hh

def value (z : H x y) : M :=
  U.f (represent x y z).choose (represent x y z).choose_spec.choose

theorem value_at (n : ℕ) (a : R) : U.value (atLevel x y n a) = U.f n a :=
  U.respects (represent x y (atLevel x y n a)).choose_spec.choose_spec.symm

def descend : H x y →+ M where
  toFun := U.value
  map_zero' := by
    rw [← map_zero (atLevel x y 0),value_at,map_zero]
  map_add' z t := by
    obtain ⟨n,a,b,rfl,rfl⟩ := common x y z t
    rw [← map_add,value_at,value_at,value_at,map_add]

theorem descend_at (n : ℕ) (a : R) : U.descend (atLevel x y n a) = U.f n a :=
  U.value_at n a

def lift [Module R M] (hs : ∀ n r a, U.f n (r*a) = r • U.f n a) : H x y →ₗ[R] M where
  __ := U.descend
  map_smul' r z := by
    obtain ⟨n,a,rfl⟩ := represent x y z
    change U.descend _ = r • U.descend _
    rw [← map_smul,smul_eq_mul,descend_at,descend_at,hs]

theorem lift_at [Module R M] (hs : ∀ n r a, U.f n (r*a) = r • U.f n a) (n : ℕ) (a : R) :
    U.lift hs (atLevel x y n a) = U.f n a := U.value_at n a

section
variable (B : Type) [CommRing B] [Algebra B R] [Module B M]

def restrictLift (hs : ∀ n (r : B) a, U.f n (r • a) = r • U.f n a) : H x y →ₗ[B] M where
  __ := U.descend
  map_smul' r z := by
    obtain ⟨n,a,rfl⟩ := represent x y z
    change U.descend _ = r • U.descend _
    rw [← LinearMap.map_smul_of_tower,descend_at,descend_at,hs]

theorem restrictLift_at (hs : ∀ n (r : B) a, U.f n (r • a) = r • U.f n a) (n : ℕ) (a : R) :
    U.restrictLift B hs (atLevel x y n a) = U.f n a := U.value_at n a

end
end System
end PrincipalParts
end
