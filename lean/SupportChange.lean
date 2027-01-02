module

public import CechSupport

/-!
A change of two denominators acts on supported representatives by its
determinant. The map from the top term to the actual degree-zero quotient
is constructed, with a kernel criterion and a line-vanishing test that does
not require the enlarged support to agree integrally with the original one.
-/

@[expose] public section
noncomputable section
namespace Support

open LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]


/-- Change of denominators. Rows send the old pair to the new pair. -/
structure Change (x y f h : R) where
  a : R
  b : R
  c : R
  d : R
  first : f = a*x + b*y
  second : h = c*x + d*y

namespace Change

variable {x y f h s t : R}

def det (e : Change x y f h) : R := e.a * e.d - e.b * e.c

def trans (e : Change x y f h) (g : Change f h s t) : Change x y s t :=
  ⟨g.a*e.a + g.b*e.c, g.a*e.b + g.b*e.d, g.c*e.a + g.d*e.c, g.c*e.b + g.d*e.d,
    by simp only [g.first,e.first,e.second]; ring, by simp only [g.second,e.first,e.second]; ring⟩

theorem det_trans (e : Change x y f h) (g : Change f h s t) :
    (e.trans g).det = g.det * e.det := by
  unfold det trans
  dsimp
  ring

def scale (x y r s : R) : Change x y (r*x) (s*y) :=
  ⟨r,0,0,s,by simp,by simp⟩

theorem det_scale (x y r s : R) : (scale x y r s).det = r*s := by simp [scale,det]

theorem adj (e : Change x y f h) :
    e.det*x = e.d*f-e.b*h ∧ e.det*y = e.a*h-e.c*f := by
  simp only [e.first,e.second]
  unfold det
  constructor <;> ring

theorem change_pair (e : Change x y f h) (u v : P) :
    e.det • (x • v - y • u) =
    f • (e.c • u + e.d • v) - h • (e.a • u + e.b • v) := by
  rw [smul_sub,← mul_smul,← mul_smul,e.adj.1,e.adj.2,sub_smul,sub_smul,smul_add,smul_add]
  simp only [mul_comm _ f,mul_comm _ h,mul_smul]
  abel

end Change

namespace Low
variable (K : Low R T P L Q) {x y f h : R}

theorem change (e : Change x y f h) {t : T} {u v : P} {w : L}
    (hz : K.Cycle x y t u v w) :
    K.Cycle f h t (e.a • u + e.b • v) (e.c • u + e.d • v) (e.det • w) := by
  refine ⟨?_,?_,?_⟩
  · rw [map_add,map_smul,map_smul,hz.1,hz.2.1]
    simp only [e.first,add_smul,mul_smul]
  · rw [map_add,map_smul,map_smul,hz.1,hz.2.1]
    simp only [e.second,add_smul,mul_smul]
  · rw [map_smul,hz.2.2,e.change_pair]

def transition (e : Change x y f h) : K.cycles x y →ₗ[R] K.cycles f h where
  toFun z := ⟨(z.val.1,e.a • z.val.2.1 + e.b • z.val.2.2.1,
      e.c • z.val.2.1 + e.d • z.val.2.2.1,e.det • z.val.2.2.2),
    K.change e z.property⟩
  map_add' u v := by apply Subtype.ext; simp [smul_add,add_add_add_comm]
  map_smul' r u := by
    apply Subtype.ext
    simp [smul_add,smul_comm r e.a,smul_comm r e.b,smul_comm r e.c,smul_comm r e.d,
      smul_comm r e.det]

theorem transition_bounds (e : Change x y f h) {z : K.cycles x y}
    (hb : z ∈ K.bounds x y) : K.transition e z ∈ K.bounds f h := by
  obtain ⟨t,a,b,q,ht,ha,hb',hq⟩ := hb
  refine ⟨t,e.a • a + e.b • b,e.c • a + e.d • b,e.det • q,ht,?_,?_,?_⟩
  · change e.a • z.val.2.1 + e.b • z.val.2.2.1 = f • t + _
    rw [ha,hb',map_add,map_smul,map_smul]
    simp only [e.first,add_smul,mul_smul,smul_add]
    abel
  · change e.c • z.val.2.1 + e.d • z.val.2.2.1 = h • t + _
    rw [ha,hb',map_add,map_smul,map_smul]
    simp only [e.second,add_smul,mul_smul,smul_add]
    abel
  · change e.det • z.val.2.2.2 = _
    rw [hq,smul_add,e.change_pair,map_smul]

def enlarge (e : Change x y f h) : (K.cycles x y ⧸ K.bounds x y) →ₗ[R]
    (K.cycles f h ⧸ K.bounds f h) :=
  (K.bounds x y).liftQ ((K.bounds f h).mkQ.comp (K.transition e))
    (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr (K.transition_bounds e hz))

theorem natural (e : Change x y f h) (z : K.cycles x y ⧸ K.bounds x y) :
    K.augmentation f h (K.enlarge e z) = K.augmentation x y z := by
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Regularity on degree zero and one, and vanishing of the second
differential on the thickening. -/
structure Stage (K : Low R T P L Q) (x y : R) : Prop where
  regular : IsSMulRegular T x
  middle : Middle T x y
  syzygy : Middle P x y
  covers : ∀ w : L, w ∈ K.thickCycles x y

namespace Stage
variable {K} (S : K.Stage x y)
include S in
theorem lift (w : L) : ∃ u v t, K.Cycle x y t u v w := by
  obtain ⟨u,v,h⟩ := S.covers w
  have hd := K.db w
  rw [h,map_sub,map_smul,map_smul,sub_eq_zero] at hd
  obtain ⟨t,hu,hv⟩ := S.middle _ _ hd
  exact ⟨u,v,t,hu,hv,h⟩

def supported : L →ₗ[R] K.thickH x y :=
  (K.thickBound x y).mkQ.codRestrict _ (fun w => ⟨w,S.covers w,rfl⟩)

def psi : L →ₗ[R] (T ⧸ K.d.range) :=
  (K.augmentation x y).comp
    ((K.thickEquiv x y S.regular S.middle S.syzygy).symm.toLinearMap.comp S.supported)

theorem value {t : T} {u v : P} {w : L} (hz : K.Cycle x y t u v w) :
    S.psi w = K.d.range.mkQ t := by
  let z : K.cycles x y := ⟨(t,u,v,w),hz⟩
  let e := K.thickEquiv x y S.regular S.middle S.syzygy
  have he : S.supported w = e (Submodule.Quotient.mk z) := Subtype.ext rfl
  change K.augmentation x y (e.symm (S.supported w)) = _
  rw [he,e.symm_apply_apply]
  rfl

theorem kernel (w : L) : S.psi w = 0 ↔ ∃ u v, K.Cycle x y 0 u v w := by
  constructor
  · intro hw
    obtain ⟨u,v,t,hz⟩ := S.lift w
    rw [S.value hz,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hw
    obtain ⟨r,rfl⟩ := hw
    refine ⟨u-x • r,v-y • r,?_,?_,?_⟩
    · rw [map_sub,hz.1,map_smul,smul_zero,sub_self]
    · rw [map_sub,hz.2.1,map_smul,smul_zero,sub_self]
    · rw [hz.2.2,smul_sub,smul_sub,smul_comm x y]
      abel
  rintro ⟨u,v,h⟩
  rw [S.value h,map_zero]

theorem thick_zero {w : L} (hw : w ∈ K.thickBound x y) : S.psi w = 0 := by
  obtain ⟨a,b,q,rfl⟩ := hw
  exact (S.kernel _).mpr ⟨K.b a,K.b b,by simp [Cycle,K.db,K.bc]⟩

theorem transition_value (e : Change x y f h) (U : K.Stage f h) (w : L) :
    U.psi (e.det • w) = S.psi w := by
  obtain ⟨u,v,t,hz⟩ := S.lift w
  rw [U.value (K.change e hz),S.value hz]

theorem exact_at_tensor : S.psi.range = (K.restriction x y).ker := by
  rw [← K.exact_global]
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h : K.Cycle x y z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2 := z.property
  exact ⟨_,S.value h⟩

/-- The enlarged denominators need only be regular. The zero differential
condition on their thickening is unnecessary. -/
theorem kill_enlarged (e : Change x y f h) (hf : IsSMulRegular T f)
    (hp : Middle P f h) {w w' : L} {u v : P}
    (hw : K.Cycle f h 0 u v w') (ht : e.det • w - w' ∈ K.thickBound f h) :
    S.psi w = 0 := by
  obtain ⟨a,b,t,h₀⟩ := S.lift w
  have k := K.change e h₀
  have hh : K.Cycle f h t (e.a • a + e.b • b - u) (e.c • a + e.d • b - v)
      (e.det • w - w') := by
    refine ⟨by rw [map_sub,k.1,hw.1,smul_zero,sub_zero],
      by rw [map_sub,k.2.1,hw.2.1,smul_zero,sub_zero],?_⟩
    rw [map_sub,k.2.2,hw.2.2,smul_sub,smul_sub]
    abel
  obtain ⟨r,_,_,_,hr,-⟩ := (K.boundary_iff _ _ hf hp hh).mpr ht
  rw [S.value h₀]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,hr.symm⟩

end Stage
end Low
end Support
end
