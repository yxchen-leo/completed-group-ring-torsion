module

public import AugmentedTotal

/-!
Actual differentials and the cycle and boundary submodules.
The outgoing condition on the bottom component follows from
regularity on the preceding chain module.
-/

@[expose] public section
noncomputable section
namespace Support.Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (x y : R)

abbrev Triple (x y : R) (T P L : Type) [AddCommGroup P] [AddCommGroup L]
    [Module R P] [Module R L] := T × Away x P × Away y P × Away (x*y) L

def differential (d : P →ₗ[R] T) (b : L →ₗ[R] P) (c : Q →ₗ[R] L) :
    Triple x y P L Q →ₗ[R] Triple x y T P L where
  toFun z := (d z.1,base x z.1 - localMap x b z.2.1,base y z.1 - localMap y b z.2.2.1,
    restrict y x (mul_comm y x) z.2.2.1 - restrict x y rfl z.2.1 + localMap (x*y) c z.2.2.2)
  map_add' _ _ := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add,Prod.mk.injEq]
    exact ⟨trivial,by abel,by abel,by abel⟩
  map_smul' _ _ := by simp [smul_sub,smul_add]

theorem loc_base (d : P →ₗ[R] T) (u : P) :
    localMap x d (base x u) = base x (d u) :=
  IsLocalizedModule.map_apply (Submonoid.powers x) (LocalizedModule.mkLinearMap _ _)
    (LocalizedModule.mkLinearMap _ _) d u

theorem restrict_base {z : R} (e : x*y=z) (u : P) :
    restrict x y e (base x u) = base z u :=
  IsLocalizedModule.lift_apply (Submonoid.powers x) (LocalizedModule.mkLinearMap _ _)
    (base z) (invert x y e) u

theorem loc_restrict {z : R} (e : x*y=z) (d : P →ₗ[R] T) (u : Away x P) :
    localMap z d (restrict x y e u) = restrict x y e (localMap x d u) := by
  obtain ⟨n,v,rfl⟩ := represent x u
  rw [restrict_frac,local_frac,local_frac,restrict_frac,map_smul]

theorem loc_square (d : P →ₗ[R] T) (b : L →ₗ[R] P) (h : ∀ t, d (b t) = 0) (u : Away x L) :
    localMap x d (localMap x b u) = 0 := by
  obtain ⟨n,v,rfl⟩ := represent x u
  rw [local_frac,local_frac,h,map_zero]

variable {N : Type} [AddCommGroup N] [Module R N]

theorem differential_square (a : T →ₗ[R] N) (d : P →ₗ[R] T) (b : L →ₗ[R] P)
    (c : Q →ₗ[R] L) (ha : ∀ t, a (d t) = 0) (hd : ∀ t, d (b t) = 0)
    (hb : ∀ t, b (c t) = 0) (z : Triple x y P L Q) :
    differential x y a d b (differential x y d b c z) = 0 := by
  simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,ha,map_add,map_sub,loc_base,
    loc_square x d b hd,loc_square y d b hd,loc_square (x*y) b c hb,
    restrict_base,loc_restrict,sub_zero,sub_self,add_zero]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change _ = (0:Away (x*y) P)
  abel_nf

end Support.Charts
end

noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable {N : Type} [AddCommGroup N] [Module R N]
  (a : T →ₗ[R] N) (ha : ∀ t, a (K.d t) = 0)

include ha in
theorem outgoing_kernel (hx : IsSMulRegular N x) :
    K.totalCycles x y = (differential x y a K.d K.b).ker := by
  ext z
  rcases z with ⟨t,u,v,w⟩
  rw [LinearMap.mem_ker]
  change K.TotalCycle x y t u v w ↔ _
  simp only [TotalCycle,differential,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,
    sub_eq_zero,add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨hu,hv,hw⟩
    refine ⟨?_,hu.symm,hv.symm,hw.symm⟩
    have hz : base x (a t) = base x (0:N) := by
      rw [← loc_base,← hu,loc_square x a K.d ha,map_zero]
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_iff_exists
      (Submonoid.powers x) (LocalizedModule.mkLinearMap _ N)).mp hz
    exact hx.pow n hn
  rintro ⟨_,hu,hv,hw⟩
  exact ⟨hu.symm,hv.symm,hw.symm⟩

theorem incoming_range :
    (K.totalBounds x y).map (K.totalCycles x y).subtype =
      (differential x y K.d K.b K.c).range := by
  apply le_antisymm
  · rintro _ ⟨z,⟨r,u,v,w,ht,hu,hv,hw⟩,rfl⟩
    exact ⟨(r,u,v,w),Prod.ext ht.symm (Prod.ext hu.symm (Prod.ext hv.symm hw.symm))⟩
  rintro _ ⟨z,rfl⟩
  let a : T →ₗ[R] T := 0
  have he := differential_square x y a K.d K.b K.c (fun _ => rfl) K.db K.bc z
  let t := differential x y K.d K.b K.c z
  have ht : t ∈ K.totalCycles x y := by
    change differential x y a K.d K.b t = 0 at he
    simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,sub_eq_zero,
      add_eq_zero_iff_eq_neg] at he
    exact ⟨he.2.1.symm,he.2.2.1.symm,he.2.2.2.symm⟩
  exact ⟨⟨t,ht⟩,⟨z.1,z.2.1,z.2.2.1,z.2.2.2,rfl,rfl,rfl,rfl⟩,rfl⟩

end Support.Low
end
