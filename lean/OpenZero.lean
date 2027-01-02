module

public import SupportedLimit

/-!
Homology on the punctured plane via a directed system of two-open
complexes with a common denominator. A class is zero precisely when
a later numerator is a boundary. We also calculate the kernel of
restriction from the ordinary quotient.
-/

@[expose] public section

noncomputable section
namespace Support
open Module
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]

def shift (x y : R) (i : ℕ) : T × T × P →ₗ[R] T × T × P where
  toFun z := (x^i • z.1,y^i • z.2.1,(x*y)^i • z.2.2)
  map_add' a b := by simp [smul_add]
  map_smul' r a := by simp [smul_comm r]

theorem shift_zero (x y : R) (z : T × T × P) : shift x y 0 z = z := by simp [shift]

theorem shift_add (x y : R) (i j : ℕ) (z : T × T × P) :
    shift x y j (shift x y i z) = shift x y (i+j) z := by
  simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,← mul_smul,← pow_add,Nat.add_comm j i]

namespace Low
variable (K : Low R T P L Q) (x y : R)

def diff (n : ℕ) : P × P × L →ₗ[R] T × T × P :=
  (K.openCycles (x^n) (y^n)).subtype.comp (K.openDiff (x^n) (y^n))

theorem diff_apply (n : ℕ) (z : P × P × L) :
    K.diff x y n z = (K.d z.1,K.d z.2.1,x^n • z.2.1 - y^n • z.1 - K.b z.2.2) := rfl

theorem diff_shift (n i : ℕ) (z : P × P × L) :
    K.diff x y (n+i) (shift x y i z) = shift x y i (K.diff x y n z) := by
  simp only [diff_apply,shift,LinearMap.coe_mk,AddHom.coe_mk,map_smul,Prod.mk.injEq,true_and]
  module

theorem cycle_shift (n i : ℕ) {z : T × T × P} (hz : z ∈ K.openCycles (x^n) (y^n)) :
    shift x y i z ∈ K.openCycles (x^(n+i)) (y^(n+i)) := by
  change K.d z.2.2 = _ at hz
  change K.d ((x*y)^i • z.2.2) = x^(n+i) • y^i • z.2.1 - y^(n+i) • x^i • z.1
  rw [map_smul,hz]
  module

abbrev ZeroCycles (n : ℕ) := K.openCycles (x^n) (y^n)
abbrev HZero (n : ℕ) := K.ZeroCycles x y n ⧸ (K.openDiff (x^n) (y^n)).range

def moveZero (i j : ℕ) (h : i ≤ j) : K.ZeroCycles x y i →ₗ[R] K.ZeroCycles x y j :=
  ((shift x y (j-i)).comp (K.ZeroCycles x y i).subtype).codRestrict _
    (fun z => by
      have hh := K.cycle_shift x y i (j-i) z.property
      rw [Nat.add_sub_of_le h] at hh
      exact hh)

def pushZero (i j : ℕ) (h : i ≤ j) : K.HZero x y i →ₗ[R] K.HZero x y j :=
  (K.openDiff (x^i) (y^i)).range.mapQ (K.openDiff (x^j) (y^j)).range
    (K.moveZero x y i j h) (by
      rintro _ ⟨z,rfl⟩
      refine ⟨shift x y (j-i) z,Subtype.ext ?_⟩
      have hh := K.diff_shift x y i (j-i) z
      rw [Nat.add_sub_of_le h] at hh
      exact hh)

theorem pushZero_mk (i j : ℕ) (h : i ≤ j) (z : K.ZeroCycles x y i) :
    K.pushZero x y i j h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (K.moveZero x y i j h z) := rfl

instance directed_zero : DirectedSystem (K.HZero x y) (fun ⦃i j⦄ h => K.pushZero x y i j h) := by
  constructor
  · intro i w
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [pushZero_mk]
    congr 1
    apply Subtype.ext
    change shift x y (i-i) z.val = _
    rw [Nat.sub_self,shift_zero]
  intro k j i hij hjk w
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [pushZero_mk,pushZero_mk,pushZero_mk]
  congr 1
  apply Subtype.ext
  change shift x y (k-j) (shift x y (j-i) z.val) = shift x y (k-i) z.val
  rw [shift_add,show j-i+(k-j) = k-i by omega]

abbrev OpenZero := Module.DirectLimit (K.HZero x y) (K.pushZero x y)
def zeroAt (i : ℕ) : K.HZero x y i →ₗ[R] K.OpenZero x y :=
  Module.DirectLimit.of R ℕ _ _ i

theorem zeroAt_zero (i : ℕ) (z : K.ZeroCycles x y i) :
    K.zeroAt x y i (Submodule.Quotient.mk z) = 0 ↔
      ∃ j : ℕ, shift x y j z.val ∈ (K.diff x y (i+j)).range := by
  constructor
  · intro hz
    obtain ⟨m,h,hm⟩ := Module.DirectLimit.of.zero_exact hz
    rw [pushZero_mk,Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨w,hw⟩ := hm
    refine ⟨m-i,w,?_⟩
    rw [Nat.add_sub_of_le h]
    exact congrArg Subtype.val hw
  rintro ⟨j,w,hw⟩
  have h : i ≤ i+j := Nat.le_add_right _ _
  have hm : K.pushZero x y i (i+j) h (Submodule.Quotient.mk z) = 0 := by
    rw [pushZero_mk,Submodule.Quotient.mk_eq_zero]
    refine ⟨w,Subtype.ext ?_⟩
    change K.diff x y (i+j) w = shift x y (i+j-i) z.val
    rwa [Nat.add_sub_cancel_left]
  unfold zeroAt
  rw [← Module.DirectLimit.of_f (hij:=h),hm,map_zero]

def openRestriction : (T ⧸ K.d.range) →ₗ[R] K.OpenZero x y :=
  (K.zeroAt x y 0).comp (K.restriction (x^0) (y^0))

theorem openRestriction_kernel (z : T ⧸ K.d.range) :
    K.openRestriction x y z = 0 ↔ ∃ i : ℕ, K.restriction (x^i) (y^i) z = 0 := by
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change K.zeroAt x y 0 (Submodule.Quotient.mk (K.diag (x^0) (y^0) t)) = 0 ↔
    ∃ i : ℕ, K.toOpen (x^i) (y^i) t = 0
  rw [zeroAt_zero]
  apply exists_congr
  intro i
  rw [Nat.zero_add,vanishing_open]
  have hv : shift x y i (K.diag (x^0) (y^0) t).val = (x^i • t,y^i • t,(0:P)) := by
    simp [shift,diag]
  rw [hv]
  constructor
  · rintro ⟨⟨a,b,c⟩,e⟩
    rw [diff_apply,Prod.mk.injEq,Prod.mk.injEq,sub_eq_zero] at e
    exact ⟨a,b,c,e.1,e.2.1,e.2.2.symm⟩
  rintro ⟨a,b,c,ha,hb,hc⟩
  exact ⟨(a,b,c),by simp only [diff_apply,ha,hb,hc,sub_self]⟩

end Low
end Support
end
