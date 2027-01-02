module

public import OpenBoundary

/-!
The first restriction and the integral connecting map after
passage to the punctured direct limit. The only requirements on
the target coordinates are the boundary test, value and exhaustivity.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

abbrev First := K.d.ker ⧸ K.b.range.comap K.d.ker.subtype

def enter (i : ℕ) : K.d.ker →ₗ[R] K.near x y 0 i where
  toFun z := ⟨(x^i • z.val,y^i • z.val,0),(K.near_zero x y i _).mpr (by
    have h : K.d z.val = 0 := z.property
    simp [Cycle,h,smul_comm (x^i) (y^i)])⟩
  map_add' a b := Subtype.ext (by simp [smul_add])
  map_smul' r a := Subtype.ext (by simp [smul_comm r])

def firstAt (i : ℕ) : K.First →ₗ[R] K.HOne x y 0 i :=
  (K.b.range.comap K.d.ker.subtype).mapQ (K.relations x y 0 i) (K.enter x y i) (by
    intro z hz
    obtain ⟨w,hw⟩ := (show z.val ∈ K.b.range from hz)
    apply Submodule.mem_sup_left
    refine ⟨(x^i • w,y^i • w,0),?_⟩
    change (K.b _,K.b _,x^i • y^i • w - y^i • x^i • w - K.c 0) = _
    rw [map_smul,map_smul,map_zero,hw,smul_comm (x^i) (y^i),sub_self,sub_zero]
    rfl)

def restrictOne : K.First →ₗ[R] K.OpenOne x y 0 :=
  (K.oneAt x y 0 0).comp (K.firstAt x y 0)

theorem restrict_value (i : ℕ) (z : K.d.ker) :
    K.restrictOne x y (Submodule.Quotient.mk z) =
      K.oneAt x y 0 i (Submodule.Quotient.mk (K.enter x y i z)) := by
  have hm := K.one_same x y 0 0 i (Nat.zero_le _) (K.enter x y 0 z)
  refine Eq.trans hm.symm ?_
  congr 2
  apply Subtype.ext
  change shift x y (i-0) (x^0 • z.val,y^0 • z.val,(0:L)) =
    (x^i • z.val,y^i • z.val,0)
  simp [shift]

theorem global_to_open (i : ℕ) (z : K.near x y 0 i)
    (hz : K.Boundary (x^i) (y^i) 0 z.val.1 z.val.2.1 z.val.2.2) :
    K.oneAt x y 0 i (Submodule.Quotient.mk z) ∈ Set.range (K.restrictOne x y) := by
  obtain ⟨r,a,b,q,hr,hu,hv,hw⟩ := hz
  let t : K.d.ker := ⟨r,hr.symm⟩
  refine ⟨Submodule.Quotient.mk t,?_⟩
  rw [restrict_value _ _ _ i]
  apply congrArg
  symm
  rw [← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  apply Submodule.mem_sup_left
  refine ⟨(a,b,-q),?_⟩
  change (K.b a,K.b b,x^i • b - y^i • a - K.c (-q)) =
    (z.val.1 - x^i • r,z.val.2.1 - y^i • r,z.val.2.2 - 0)
  rw [map_neg,sub_neg_eq_add,hu,hv,hw,sub_zero,add_sub_cancel_left,add_sub_cancel_left]

namespace Reading
variable {F : Type} [AddCommGroup F] [Module R F] {K x y}
  {s : ℕ → L →ₗ[R] F} (H : K.Reading x y s)

def integral : K.OpenOne x y 0 →ₗ[R] F :=
  (Submodule.quotEquivOfEqBot (lsmul R F (0:R)).range
    (by rw [map_zero,range_zero])).toLinearMap.comp (H.delta 0)

theorem integral_value (i : ℕ) (z : K.near x y 0 i) :
    H.integral (K.oneAt x y 0 i (Submodule.Quotient.mk z)) = s i z.val.2.2 := by
  rw [integral,LinearMap.comp_apply,H.value]
  rfl

theorem exact_first
    (hz : ∀ i (z : K.cycles (x^i) (y^i)), s i z.val.2.2.2 = 0 → z ∈ K.bounds (x^i) (y^i)) :
    Function.Exact (K.restrictOne x y) H.integral := by
  intro z
  constructor
  · intro he
    obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 z
    rw [H.integral_value] at he
    have hw := (K.near_zero _ _ i _).mp w.property
    exact K.global_to_open x y i w (hz i ⟨(0,w.val),hw⟩ he)
  rintro ⟨w,rfl⟩
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [K.restrict_value x y 0,H.integral_value]
  exact map_zero _

theorem exact_support (ψ : F → T ⧸ K.d.range)
    (hv : ∀ i (z : K.cycles (x^i) (y^i)), ψ (s i z.val.2.2.2) = K.d.range.mkQ z.val.1)
    (hs : ∀ a, ∃ i, ∃ z : K.cycles (x^i) (y^i), s i z.val.2.2.2 = a) :
    Function.Exact H.integral ψ := by
  intro z
  constructor
  · intro hz
    obtain ⟨i,w,rfl⟩ := hs z
    rw [hv,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨r,hr⟩ := hz
    let a := w.val.2.1 - x^i • r
    let b := w.val.2.2.1 - y^i • r
    have hw : (a,b,w.val.2.2.2) ∈ K.near x y 0 i := by
      rw [near_zero]
      have h : K.Cycle (x^i) (y^i) w.val.1 w.val.2.1 w.val.2.2.1 w.val.2.2.2 := w.property
      change K.Cycle _ _ 0 a b w.val.2.2.2
      unfold Cycle a b
      rw [map_sub,map_sub,map_smul,map_smul,hr,h.1,h.2.1,h.2.2,smul_sub,smul_sub,
        smul_comm (x^i) (y^i),sub_sub_sub_cancel_right]
      simp
    exact ⟨_,H.integral_value i ⟨_,hw⟩⟩
  rintro ⟨w,rfl⟩
  obtain ⟨i,u,rfl⟩ := K.one_rep x y 0 w
  rw [H.integral_value]
  exact (hv i ⟨(0,u.val),(K.near_zero x y _ _).mp u.property⟩).trans (map_zero _)

end Reading
end Support.Low
end
