module

public import OpenFaces

/-!
Removal of the overlap term modulo higher boundaries, with all denominators explicit.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)


/-- If the chart classes are zero, only an overlap cycle can remain. -/
theorem faces_kernel (i : ℕ) (z : K.HOne x y 0 i) (hz : K.faces x y i z = 0) :
    ∃ w : K.b.ker, ∃ hw : ((0 : P),0,w.val) ∈ K.near x y 0 i,
      z = Submodule.Quotient.mk ⟨_,hw⟩ := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [faces_mk] at hz
  have h := Prod.mk.inj hz
  obtain ⟨a,ha⟩ := (show v.val.1 ∈ K.b.range from (Submodule.Quotient.mk_eq_zero (K.b.range.comap K.d.ker.subtype)).mp h.1)
  obtain ⟨b,hb⟩ := (show v.val.2.1 ∈ K.b.range from (Submodule.Quotient.mk_eq_zero (K.b.range.comap K.d.ker.subtype)).mp h.2)
  let w := v.val.2.2 - (x^i • b - y^i • a)
  have hw : K.b w = 0 := by
    unfold w
    rw [map_sub,map_sub,map_smul,map_smul,ha,hb,((K.near_zero x y i _).mp v.property).2.2,
      sub_self]
  have hn : ((0 : P),0,w) ∈ K.near x y 0 i := (K.near_zero _ _ _ _).mpr (by
    simp [Cycle,hw])
  refine ⟨⟨w,hw⟩,hn,?_⟩
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  apply Submodule.mem_sup_left
  refine ⟨(a,b,0),?_⟩
  change (K.b a,K.b b,x^i • b - y^i • a - K.c 0) =
    (v.val.1 - 0,v.val.2.1 - 0,v.val.2.2 - w)
  rw [ha,hb,map_zero,sub_zero,sub_zero,sub_zero]
  unfold w
  rw [sub_sub_cancel]

/-- The cokernel of the degree-two restriction difference is zero as soon
as fractions extend from the first chart at the level of homology. -/
theorem overlap_kernel
    (he : ∀ (i : ℕ) (w : K.upper.First), ∃ (r : ℕ) (a : K.upper.First),
      (x*y) ^ r • w = y ^ (i+r) • a)
    (i : ℕ) (z : K.HOne x y 0 i) (hz : K.faces x y i z = 0) :
    K.oneAt x y 0 i z = 0 := by
  obtain ⟨w, hw, rfl⟩ := K.faces_kernel x y i z hz
  let w' : K.upper.d.ker := w
  obtain ⟨r,a,ha⟩ := he i (Submodule.Quotient.mk w')
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [← sub_eq_zero,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨q,hq⟩ := (show (x*y)^r • w.val - y^(i+r) • u.val ∈ K.c.range from ha)
  rw [← K.one_same x y 0 i (i+r) (Nat.le_add_right _ _)]
  suffices K.moveOne x y 0 i (i+r) (Nat.le_add_right _ _) ⟨_,hw⟩ ∈ K.relations x y 0 (i+r) by
    rw [(Submodule.Quotient.mk_eq_zero _).mpr this,map_zero]
  apply Submodule.mem_sup_left
  refine ⟨(-u.val,0,-q),?_⟩
  change (K.b (-u.val),K.b 0,x^(i+r) • (0:L) - y^(i+r) • (-u.val) - K.c (-q)) =
    shift x y (i+r-i) ((0:P),0,w.val)
  have hu : K.b u.val = 0 := u.property
  rw [map_neg,hu,neg_zero,map_zero,smul_zero,smul_neg,map_neg,hq,zero_sub,neg_neg,
    sub_neg_eq_add,add_sub_cancel,Nat.add_sub_cancel_left]
  simp [shift]

end Support.Low
end
