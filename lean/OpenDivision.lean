module

public import OpenZero
public import OverlapLift

/-!
A punctured class killed by p is a boundary after clearing
denominators. Thus H₀ of the punctured complex has no p-torsion.
Every punctured cycle modulo p^a lifts, even before passage to
homology, after one finite change of denominators.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y p : R) (J : Submodule R L)
  (hc : K.Charts x y p J) (hg : K.GenericTwo x y p)
  (ht : IsSMulRegular T p) (hp : IsSMulRegular P p)

include ht hc in
theorem strip_open (n : ℕ) {a b : T} {t u v : P} {w : L}
    (hu : K.d u = p • a) (hv : K.d v = p • b)
    (hw : x^n • v - y^n • u - K.b w = p • t) :
    ∃ (i : ℕ) (s r : P) (z : L), K.d s = x^i • a ∧ K.d r = y^i • b ∧
      K.b z = p • (x^(n+i) • r - y^(n+i) • s - (x*y)^i • t) := by
  have he : x^n • v - y^n • u ∈ K.negligible p :=
    ⟨w,t,sub_eq_iff_eq_add'.mp hw⟩
  obtain ⟨i,A,B,⟨c,_,h⟩,⟨C,s,hA⟩,⟨D,r,hB⟩⟩ := K.open_lift x y p J hc n
    (u:=u) (v:=v) ⟨a,hu⟩ ⟨b,hv⟩ he
  have ha := h.1.trans (smul_zero _)
  have hb := h.2.1.trans (smul_zero _)
  refine ⟨i,s,r,(x*y)^i • w - (c + (x^(n+i) • D - y^(n+i) • C)),?_,?_,?_⟩
  · have e := congrArg K.d hA
    rw [map_sub,map_smul,map_add,K.db,ha,sub_zero,zero_add,map_smul,hu] at e
    exact ht (e.symm.trans (smul_comm _ _ _))
  · have e := congrArg K.d hB
    rw [map_sub,map_smul,map_add,K.db,hb,sub_zero,zero_add,map_smul,hv] at e
    exact ht (e.symm.trans (smul_comm _ _ _))
  rw [map_sub,map_smul,map_add,h.2.2,map_sub,map_smul,map_smul,
    show K.b w = x^n • v - y^n • u - p • t by rw [← hw]; abel]
  rw [show (x*y)^i • (x^n • v - y^n • u - p • t) =
    x^(n+i) • y^i • v - y^(n+i) • x^i • u - p • (x*y)^i • t by module,
    sub_eq_iff_eq_add.mp hA,sub_eq_iff_eq_add.mp hB]
  module

include hc hg ht hp

theorem cancel_open (n : ℕ) (z : T × T × P)
    (hz : p • z ∈ (K.diff x y n).range) :
    ∃ k : ℕ, shift x y k z ∈ (K.diff x y (n+k)).range := by
  obtain ⟨a,b,t⟩ := z
  obtain ⟨⟨u,v,w⟩,he⟩ := hz
  change (K.d u,K.d v,x^n • v - y^n • u - K.b w) = (p • a,p • b,p • t) at he
  rw [Prod.mk.injEq,Prod.mk.injEq] at he
  obtain ⟨i,s,r,c,hs,hr,hc'⟩ := K.strip_open x y p J hc ht n he.1 he.2.1 he.2.2
  let e := x^(n+i) • r - y^(n+i) • s - (x*y)^i • t
  have hd : K.d e = 0 := by
    apply ht
    change p • K.d e = p • (0:T)
    rw [smul_zero,← map_smul,show p • e = K.b c from hc'.symm,K.db]
  obtain ⟨j,q,k,l,hk⟩ := K.overlap x y p hg (n+i) c ⟨_,hc'⟩
  have h' := congrArg K.b hk
  rw [map_smul,map_add,map_add,map_smul,map_smul,K.bc,add_zero,map_smul,hc'] at h'
  have hl : K.b l = (x*y)^j • e - y^(n+i+j) • q • e := by
    apply hp
    change p • K.b l = p • _
    rw [← sub_eq_iff_eq_add'.mpr h']
    unfold e
    module
  refine ⟨i+j,(x^j • s + q • e,y^j • r,l),?_⟩
  change (K.d _,K.d _,_ - K.b l) =
    (x^(i+j) • a,y^(i+j) • b,(x*y)^(i+j) • t)
  rw [map_add,map_smul,map_smul,map_smul,hs,hr,hd,smul_zero,add_zero,hl]
  simp only [Prod.mk.injEq]
  unfold e
  exact ⟨by module,by module,by module⟩

omit hc hg ht hp

def Cancels : Prop :=
  ∀ n z, p • z ∈ (K.diff x y n).range →
    ∃ k, shift x y k z ∈ (K.diff x y (n+k)).range

variable (C : K.Cancels x y p)
include C

theorem cancel_power (m n : ℕ) (z : T × T × P)
    (hz : p^m • z ∈ (K.diff x y n).range) :
    ∃ k : ℕ, shift x y k z ∈ (K.diff x y (n+k)).range := by
  induction m generalizing n z with
  | zero => exact ⟨0,by simpa [shift_zero] using hz⟩
  | succ m ih =>
    rw [pow_succ',mul_smul] at hz
    obtain ⟨i,hi⟩ := C n _ hz
    rw [map_smul] at hi
    obtain ⟨j,hj⟩ := ih (n+i) (shift x y i z) hi
    rw [shift_add,Nat.add_assoc] at hj
    exact ⟨i+j,hj⟩

theorem regular_of_cancel : IsSMulRegular (K.OpenZero x y) p := by
  let := Module.addCommMonoidToAddCommGroup R (M := K.OpenZero x y)
  apply (injective_iff_map_eq_zero (LinearMap.lsmul R (K.OpenZero x y) p)).mpr
  intro z hz
  obtain ⟨i,u,rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  change p • K.zeroAt x y i (Submodule.Quotient.mk w) = 0 at hz
  rw [← map_smul,← Submodule.Quotient.mk_smul,zeroAt_zero] at hz
  obtain ⟨j,hj⟩ := hz
  change shift x y j (p • w.val) ∈ _ at hj
  rw [map_smul] at hj
  obtain ⟨k,hk⟩ := C (i+j) _ hj
  rw [shift_add,Nat.add_assoc] at hk
  exact (K.zeroAt_zero x y _ _).mpr ⟨j+k,hk⟩

/-- Lift a cycle modulo a power literally after increasing the denominators. -/
theorem lift_exact (a n : ℕ) (z : P × P × L)
    (hz : ∃ w, K.diff x y n z = p^a • w) :
    ∃ (k : ℕ) (u v : P × P × L), K.diff x y (n+k) u = 0 ∧
      shift x y k z = u + p^a • v := by
  obtain ⟨w,hw⟩ := hz
  obtain ⟨k,v,hv⟩ := K.cancel_power x y p C a n w ⟨z,hw⟩
  refine ⟨k,shift x y k z - p^a • v,v,?_,(sub_add_cancel _ _).symm⟩
  rw [map_sub,diff_shift,hw,map_smul,map_smul,hv,sub_self]

omit C
include hc hg ht hp

theorem regular_open : IsSMulRegular (K.OpenZero x y) p :=
  K.regular_of_cancel x y p (K.cancel_open x y p J hc hg ht hp)

end Support.Low
end
