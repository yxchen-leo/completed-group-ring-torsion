module

public import TorsionSpec

/-!
The two-coordinate augmented Čech construction at a finite pair of
denominators. For a low-degree segment of any chain complex we construct
the maps, compute the boundary subgroup and identify the supported quotient
with homology on the thickening. Taking consecutive segments gives the
comparison in higher degrees. The three exactness statements are at the
punctured, supported and global positions of the row in Section 3.
-/

@[expose] public section
noncomputable section
namespace Support

open LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]

/-- Four consecutive terms in homological degrees 3, 2, 1 and 0. -/
structure Low (R T P L Q : Type) [CommRing R] [AddCommGroup T] [AddCommGroup P]
    [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q] where
  d : P →ₗ[R] T
  b : L →ₗ[R] P
  c : Q →ₗ[R] L
  db : ∀ z, d (b z) = 0
  bc : ∀ z, b (c z) = 0

/-- Exactness in the middle of the two-element Koszul complex. -/
def Middle (P : Type) [AddCommGroup P] [Module R P] (x y : R) : Prop :=
  ∀ u v : P, x • v = y • u → ∃ t, u = x • t ∧ v = y • t

namespace Low
variable (K : Low R T P L Q) (x y : R)

/-- A cycle in degree zero of the augmented two-open complex at the
specified pair of denominators. The difference on the overlap is y-open
minus x-open. -/
def Cycle (t : T) (u v : P) (w : L) : Prop :=
  K.d u = x • t ∧ K.d v = y • t ∧ K.b w = x • v - y • u

def cycles : Submodule R (T × P × P × L) where
  carrier := {z | K.Cycle x y z.1 z.2.1 z.2.2.1 z.2.2.2}
  zero_mem' := by simp [Cycle]
  add_mem' := by
    rintro a b ⟨au,av,aw⟩ ⟨bu,bv,bw⟩
    change K.Cycle _ _ _ _ _ _
    simp only [Cycle,Prod.fst_add,Prod.snd_add,map_add,smul_add,au,av,aw,bu,bv,bw]
    exact ⟨trivial,trivial,by abel⟩
  smul_mem' := by
    rintro r a ⟨au,av,aw⟩
    change K.Cycle _ _ _ _ _ _
    simp only [Cycle,Prod.smul_fst,Prod.smul_snd,map_smul,au,av,aw,smul_sub,
      smul_comm r x,smul_comm r y]
    exact ⟨trivial,trivial,trivial⟩

/-- Actual degree-one boundaries in the total complex. -/
def Boundary (t : T) (u v : P) (w : L) : Prop :=
  ∃ (r : P) (a b : L) (q : Q), t = K.d r ∧ u = x • r + K.b a ∧
    v = y • r + K.b b ∧ w = x • b - y • a + K.c q

/-- Boundaries in degree two on the thickened closed subset. -/
def thickBound : Submodule R L where
  carrier := {w | ∃ (a b : L) (q : Q), w = x • b - y • a + K.c q}
  zero_mem' := ⟨0,0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,q,rfl⟩ ⟨a',b',q',rfl⟩
    exact ⟨a+a',b+b',q+q',by rw [smul_add,smul_add,map_add]; abel⟩
  smul_mem' := by
    rintro s _ ⟨a,b,q,rfl⟩
    exact ⟨s • a,s • b,s • q,by rw [smul_add,smul_sub,smul_comm s x,smul_comm s y,map_smul]⟩

def top : K.cycles x y →ₗ[R] L where
  toFun z := z.val.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def face : K.cycles x y →ₗ[R] T where
  toFun z := z.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compare := (K.thickBound x y).mkQ.comp (K.top x y)

def forget := K.d.range.mkQ.comp (K.face x y)

/-- Computation of the total boundary subgroup by the overlap coordinate. -/
theorem boundary_iff (hx : IsSMulRegular T x) (hp : Middle P x y)
    {t : T} {u v : P} {w : L} (hz : K.Cycle x y t u v w) :
    K.Boundary x y t u v w ↔ w ∈ K.thickBound x y := by
  constructor
  · rintro ⟨r,a,b,q,_,_,_,hw⟩
    exact ⟨a,b,q,hw⟩
  rintro ⟨a,b,q,hq⟩
  have hs := hz.2.2
  rw [hq,map_add,K.bc,add_zero,map_sub,map_smul,map_smul] at hs
  have he : x • (v - K.b b) = y • (u - K.b a) := by
    rw [smul_sub,smul_sub]
    rw [← sub_eq_zero]
    calc
      _ = x • v - y • u - (x • K.b b - y • K.b a) := by abel
      _ = 0 := sub_eq_zero.mpr hs.symm
  obtain ⟨r,hr,hr'⟩ := hp _ _ he
  refine ⟨r,a,b,q,hx ?_,sub_eq_iff_eq_add.mp hr,sub_eq_iff_eq_add.mp hr',hq⟩
  have h := congrArg K.d hr
  rwa [map_sub,hz.1,K.db,sub_zero,map_smul] at h

/-- The boundary submodule, specified by chains one degree higher. -/
def bounds : Submodule R (K.cycles x y) where
  carrier := {z | K.Boundary x y z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2}
  zero_mem' := ⟨0,0,0,0,by simp⟩
  add_mem' := by
    rintro z z' ⟨r,a,b,q,hr,ha,hb,hq⟩ ⟨s,c,d,w,hs,hc,hd,hw⟩
    refine ⟨r+s,a+c,b+d,q+w,?_⟩
    simp only [Submodule.coe_add,Prod.fst_add,Prod.snd_add,hr,hs,ha,hb,hq,hc,hd,hw,
      smul_add,map_add]
    exact ⟨trivial,by abel,by abel,by abel⟩
  smul_mem' := by
    rintro s z ⟨r,a,b,q,hr,ha,hb,hq⟩
    refine ⟨s • r,s • a,s • b,s • q,?_⟩
    simp only [Submodule.coe_smul_of_tower,Prod.smul_fst,Prod.smul_snd,hr,ha,hb,hq,
      smul_add,smul_sub,map_smul,smul_comm s x,smul_comm s y]
    exact ⟨trivial,trivial,trivial,trivial⟩

theorem comparison_kernel (hx : IsSMulRegular T x) (hp : Middle P x y) :
    K.bounds x y = (K.compare x y).ker := by
  ext z
  exact (K.boundary_iff x y hx hp (t := z.val.1) (u := z.val.2.1)
    (v := z.val.2.2.1) (w := z.val.2.2.2) z.property).trans
      (Submodule.Quotient.mk_eq_zero _).symm

def thickCycles : Submodule R L where
  carrier := {w | ∃ u v : P, K.b w = x • v - y • u}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro a b ⟨u,v,h⟩ ⟨u',v',h'⟩
    exact ⟨u+u',v+v',by rw [map_add,h,h',smul_add,smul_add]; abel⟩
  smul_mem' := by
    rintro r a ⟨u,v,h⟩
    exact ⟨r • u,r • v,by rw [map_smul,h,smul_sub,smul_comm r x,smul_comm r y]⟩

def thickH := (K.thickCycles x y).map (K.thickBound x y).mkQ

theorem comparison_image (ht : Middle T x y) : (K.compare x y).range = K.thickH x y := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    have h : K.Cycle x y z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2 := z.property
    exact ⟨_,⟨_,_,h.2.2⟩,rfl⟩
  rintro _ ⟨w,⟨u,v,hw⟩,rfl⟩
  have h := K.db w
  rw [hw,map_sub,map_smul,map_smul,sub_eq_zero] at h
  obtain ⟨t,hu,hv⟩ := ht _ _ h
  exact ⟨⟨(t,u,v,w),hu,hv,hw⟩,rfl⟩

/-- Finite-stage comparison, induced by reading the overlap coordinate. -/
def thickEquiv (hx : IsSMulRegular T x) (ht : Middle T x y) (hp : Middle P x y) :
    (K.cycles x y ⧸ K.bounds x y) ≃ₗ[R] K.thickH x y :=
  (Submodule.quotEquivOfEq _ _ (K.comparison_kernel x y hx hp)).trans
    ((K.compare x y).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (K.comparison_image x y ht)))

/-- The augmentation is independent of a representative. -/
theorem bounds_le : K.bounds x y ≤ (K.forget x y).ker := by
  rintro z ⟨r,_,_,_,hr,-⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,hr.symm⟩

def augmentation : (K.cycles x y ⧸ K.bounds x y) →ₗ[R] (T ⧸ K.d.range) :=
  (K.bounds x y).liftQ (K.forget x y) (K.bounds_le x y)

/-- Punctured degree-one cycles, embedded with zero augmentation. -/
def punctured : Submodule R (K.cycles x y) := (K.face x y).ker

def connecting := (K.bounds x y).mkQ.comp (K.punctured x y).subtype

theorem exact_support : (K.connecting x y).range = (K.augmentation x y).ker := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    change K.d.range.mkQ (K.face x y z.val) = 0
    rw [show K.face x y z.val = 0 from z.property,map_zero]
  intro a ha
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (K.bounds x y) a
  obtain ⟨r,hr⟩ := (Submodule.Quotient.mk_eq_zero K.d.range).mp
    (show Submodule.Quotient.mk z.val.1 = 0 from ha)
  let t : K.cycles x y := ⟨(K.d r,x • r,y • r,0),by
    change K.Cycle _ _ _ _ _ _
    simp [Cycle,smul_comm x y]⟩
  have ht : t ∈ K.bounds x y := ⟨r,0,0,0,by simp [t]⟩
  have hz : z-t ∈ K.punctured x y := by
    change K.face x y (z-t) = 0
    rw [map_sub,sub_eq_zero]
    exact hr.symm
  refine ⟨⟨z-t,hz⟩,?_⟩
  change Submodule.Quotient.mk (z-t) = _
  rw [Submodule.Quotient.mk_sub,(Submodule.Quotient.mk_eq_zero _).mpr ht,sub_zero]

/-- The connecting class vanishes exactly for the restriction of a global
one-cycle up to a punctured boundary. -/
theorem exact_open {u v : P} {w : L}
    (hz : K.Cycle x y 0 u v w) :
    K.connecting x y ⟨⟨(0,u,v,w),hz⟩,rfl⟩ = 0 ↔
      ∃ (r : P) (a b : L) (q : Q), K.d r = 0 ∧
        u = x • r + K.b a ∧ v = y • r + K.b b ∧ w = x • b - y • a + K.c q := by
  rw [connecting,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change K.Boundary x y 0 u v w ↔ _
  simp only [Boundary,eq_comm (a := (0 : T))]

def openCycles : Submodule R (T × T × P) where
  carrier := {z | K.d z.2.2 = x • z.2.1 - y • z.1}
  zero_mem' := by simp
  add_mem' := by
    intro z t hz ht
    change K.d z.2.2 = _ at hz
    change K.d t.2.2 = _ at ht
    change K.d (z.2.2+t.2.2) = x • (z.2.1+t.2.1) - y • (z.1+t.1)
    rw [map_add,hz,ht,smul_add,smul_add]
    abel
  smul_mem' := by
    intro a z hz
    change K.d z.2.2 = _ at hz
    change K.d (a • z.2.2) = x • a • z.2.1 - y • a • z.1
    rw [map_smul,hz,smul_sub,smul_comm a x,smul_comm a y]

def openDiff : (P × P × L) →ₗ[R] K.openCycles x y where
  toFun z := ⟨(K.d z.1,K.d z.2.1,x • z.2.1 - y • z.1 - K.b z.2.2),by
    change K.d (_ - _ - _) = _
    rw [map_sub,map_sub,map_smul,map_smul,K.db,sub_zero]⟩
  map_add' u v := by
    apply Subtype.ext
    simp [smul_add]
    abel
  map_smul' r u := by
    apply Subtype.ext
    simp [smul_sub,smul_comm r x,smul_comm r y]

def diag : T →ₗ[R] K.openCycles x y where
  toFun t := ⟨(x • t,y • t,0),by change K.d 0 = x • y • t - y • x • t; rw [smul_comm,map_zero,sub_self]⟩
  map_add' u v := by apply Subtype.ext; simp
  map_smul' r u := by apply Subtype.ext; simp [smul_comm r x,smul_comm r y]

def toOpen := (K.openDiff x y).range.mkQ.comp (K.diag x y)

theorem vanishing_open (t : T) :
    K.toOpen x y t = 0 ↔ ∃ u v w, K.Cycle x y t u v w := by
  rw [toOpen,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨u,v,w⟩,hw⟩
    have hh : (K.d u,K.d v,x • v - y • u - K.b w) = (x • t,y • t,(0:P)) :=
      congrArg Subtype.val hw
    rw [Prod.mk.injEq,Prod.mk.injEq,sub_eq_zero] at hh
    exact ⟨u,v,w,hh.1,hh.2.1,hh.2.2.symm⟩
  rintro ⟨u,v,w,hu,hv,hw⟩
  refine ⟨(u,v,w),Subtype.ext ?_⟩
  change (K.d u,K.d v,x • v - y • u - K.b w) = (x • t,y • t,(0:P))
  rw [hu,hv,hw,sub_self]

def restriction : (T ⧸ K.d.range) →ₗ[R] (K.openCycles x y ⧸ (K.openDiff x y).range) :=
  K.d.range.liftQ (K.toOpen x y) (by
    rintro _ ⟨z,rfl⟩
    apply (K.vanishing_open x y _).mpr
    exact ⟨x • z,y • z,0,by simp [Cycle,smul_comm x y]⟩)

theorem exact_global : (K.augmentation x y).range = (K.restriction x y).ker := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (K.vanishing_open x y t.val.1).mpr ⟨_,_,_,t.property⟩
  intro z hz
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨u,v,w,hw⟩ := (K.vanishing_open x y t).mp hz
  exact ⟨Submodule.Quotient.mk (⟨(t,u,v,w),hw⟩ : K.cycles x y),rfl⟩

end Low
end Support
end
