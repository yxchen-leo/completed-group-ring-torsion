module

public import OpenDivision

/-!
H₁ on a two-open cover, using chains modulo the scalar q.
The numerator quotient includes boundaries from both charts and the
overlap. Reduction from q = 0 to every q = p^a is surjective.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y q : R)

def upper : Low R P L Q (Fin 0 → R) where
  d := K.b
  b := K.c
  c := 0
  db := K.bc
  bc := fun _ => by simp

def near (i : ℕ) : Submodule R (P × P × L) :=
  (lsmul R (T × T × P) q).range.comap (K.diff x y i)

def discarded (i : ℕ) : Submodule R (P × P × L) :=
  (K.upper.diff x y i).range ⊔ (lsmul R (P × P × L) q).range

theorem near_iff (i : ℕ) (z : P × P × L) :
    z ∈ K.near x y q i ↔ ∃ w, K.diff x y i z = q • w :=
  ⟨fun ⟨w,h⟩ => ⟨w,h.symm⟩,fun ⟨w,h⟩ => ⟨w,h.symm⟩⟩

theorem higher (i : ℕ) (w : L × L × Q) :
    K.diff x y i (K.upper.diff x y i w) = 0 := by
  simp only [diff_apply,upper,map_sub,map_smul,K.db,K.bc,sub_zero,sub_self]
  rfl

theorem discard_near (i : ℕ) : K.discarded x y q i ≤ K.near x y q i := by
  apply sup_le
  · rintro _ ⟨w,rfl⟩
    exact (K.near_iff _ _ _ _ _).mpr ⟨0,by rw [higher,smul_zero]⟩
  rintro _ ⟨w,rfl⟩
  exact (K.near_iff _ _ _ _ _).mpr ⟨_,map_smul (K.diff _ _ _) q w⟩

def relations (i : ℕ) : Submodule R (K.near x y q i) :=
  (K.discarded x y q i).comap (K.near x y q i).subtype

abbrev HOne (i : ℕ) := K.near x y q i ⧸ K.relations x y q i

theorem shift_near (i k : ℕ) {z} (hz : z ∈ K.near x y q i) :
    shift x y k z ∈ K.near x y q (i+k) := by
  obtain ⟨w,e⟩ := (K.near_iff _ _ _ _ _).mp hz
  exact (K.near_iff _ _ _ _ _).mpr ⟨shift x y k w,by rw [diff_shift,e,map_smul]⟩

theorem shift_discarded (i k : ℕ) {z} (hz : z ∈ K.discarded x y q i) :
    shift x y k z ∈ K.discarded x y q (i+k) := by
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,lsmul_apply,map_smul]
  exact Submodule.mem_sup.mpr ⟨_,⟨_,K.upper.diff_shift x y i k u⟩,_,⟨_,rfl⟩,rfl⟩

def moveOne (i j : ℕ) (h : i ≤ j) : K.near x y q i →ₗ[R] K.near x y q j :=
  ((shift x y (j-i)).comp (K.near x y q i).subtype).codRestrict _
    (fun z => by
      have hh := K.shift_near x y q i (j-i) z.property
      rw [Nat.add_sub_of_le h] at hh
      exact hh)

def pushOne (i j : ℕ) (h : i ≤ j) : K.HOne x y q i →ₗ[R] K.HOne x y q j :=
  (K.relations x y q i).mapQ (K.relations x y q j) (K.moveOne x y q i j h)
    (fun z hz => by
      have hh := K.shift_discarded x y q i (j-i) (z := z.val) hz
      rw [Nat.add_sub_of_le h] at hh
      exact hh)

theorem pushOne_mk (i j : ℕ) (h : i ≤ j) (z : K.near x y q i) :
    K.pushOne x y q i j h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (K.moveOne x y q i j h z) := rfl

instance directed_one :
    DirectedSystem (K.HOne x y q) (fun ⦃i j⦄ h => K.pushOne x y q i j h) := by
  constructor
  · intro i w
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [pushOne_mk]
    congr 1
    apply Subtype.ext
    change shift x y (i-i) z.val = _
    rw [Nat.sub_self,shift_zero]
  intro k j i hij hjk w
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [pushOne_mk,pushOne_mk,pushOne_mk]
  congr 1
  apply Subtype.ext
  change shift x y (k-j) (shift x y (j-i) z.val) = shift x y (k-i) z.val
  rw [shift_add,show j-i+(k-j) = k-i by omega]

abbrev OpenOne := Module.DirectLimit (K.HOne x y q) (K.pushOne x y q)
def oneAt (i : ℕ) : K.HOne x y q i →ₗ[R] K.OpenOne x y q :=
  Module.DirectLimit.of R ℕ _ _ i

theorem one_same (i j : ℕ) (h : i ≤ j) (z : K.near x y q i) :
    K.oneAt x y q j (Submodule.Quotient.mk (K.moveOne x y q i j h z)) =
      K.oneAt x y q i (Submodule.Quotient.mk z) :=
  Module.DirectLimit.of_f (f:=K.pushOne x y q) (hij:=h) (x:=Submodule.Quotient.mk z)

theorem one_rep (z : K.OpenOne x y q) :
    ∃ i, ∃ w : K.near x y q i, K.oneAt x y q i (Submodule.Quotient.mk w) = z := by
  obtain ⟨i,t,rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  exact ⟨i,w,rfl⟩

def rawReduce (i : ℕ) : K.near x y 0 i →ₗ[R] K.near x y q i :=
  (K.near x y 0 i).subtype.codRestrict _ (fun z => by
    obtain ⟨w,h⟩ := (K.near_iff _ _ _ _ _).mp z.property
    rw [zero_smul] at h
    exact (K.near_iff _ _ _ _ _).mpr ⟨0,h.trans (smul_zero _).symm⟩)

def reduceOne (i : ℕ) : K.HOne x y 0 i →ₗ[R] K.HOne x y q i :=
  (K.relations x y 0 i).mapQ (K.relations x y q i) (K.rawReduce x y q i)
    (fun z hz => by
      have hh : z.val ∈ K.discarded x y 0 i := hz
      obtain ⟨a,ha,_,⟨v,rfl⟩,h⟩ := Submodule.mem_sup.mp hh
      rw [lsmul_apply,zero_smul,add_zero] at h
      exact (show z.val ∈ K.discarded x y q i from h ▸ Submodule.mem_sup_left ha))

def openReduce : K.OpenOne x y 0 →ₗ[R] K.OpenOne x y q :=
  Module.DirectLimit.lift R ℕ _ _ (fun i => (K.oneAt x y q i).comp (K.reduceOne x y q i))
    (fun i j hij z => by
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact K.one_same x y q i j hij (K.rawReduce x y q i w))

theorem reduce_value (i : ℕ) (z : K.near x y 0 i) :
    K.openReduce x y q (K.oneAt x y 0 i (Submodule.Quotient.mk z)) =
      K.oneAt x y q i (Submodule.Quotient.mk (K.rawReduce x y q i z)) := by
  unfold openReduce oneAt
  erw [Module.DirectLimit.lift_of]
  rfl

theorem lift_of_cancel (p : R) (C : K.Cancels x y p) (a : ℕ) :
    Function.Surjective (K.openReduce x y (p^a)) := by
  intro z
  obtain ⟨i,w,rfl⟩ := K.one_rep x y _ z
  obtain ⟨k,u,v,hu,hv⟩ := K.lift_exact x y p C a i w.val
    ((K.near_iff _ _ _ _ _).mp w.property)
  let t : K.near x y 0 (i+k) := ⟨u,(K.near_iff _ _ _ _ _).mpr
    ⟨0,hu.trans (smul_zero _).symm⟩⟩
  have h : i ≤ i+k := Nat.le_add_right _ _
  refine ⟨K.oneAt x y 0 _ (Submodule.Quotient.mk t),?_⟩
  rw [reduce_value,← K.one_same x y (p^a) i (i+k) h w]
  apply congrArg
  symm
  rw [← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  change shift x y (i+k-i) w.val - u ∈ K.discarded x y (p^a) (i+k)
  rw [Nat.add_sub_cancel_left,hv,add_sub_cancel_left]
  exact Submodule.mem_sup_right ⟨v,rfl⟩

theorem lift_open_one (p : R) (J : Submodule R L)
    (hc : K.Charts x y p J) (hg : K.GenericTwo x y p)
    (ht : IsSMulRegular T p) (hp : IsSMulRegular P p) (a : ℕ) :
    Function.Surjective (K.openReduce x y (p^a)) :=
  K.lift_of_cancel x y p (K.cancel_open x y p J hc hg ht hp) a

end Support.Low
end
