module

public import IntegralConnecting
public import SupportedLimit
public import AugmentedFace

/-!
The exact support row in degrees one and zero over any commutative
ring. Both horizontal maps and the connecting map are defined before
identifying the supported group with its diagonal image.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

abbrev LocalHomology := K.Supported x y R

def localAt (i : ℕ) : K.Level x y i →ₗ[R] K.LocalHomology x y := K.into x y R i

theorem at_step (i j : ℕ) (h : i ≤ j) (z : K.Level x y i) :
    K.localAt x y j (K.step x y i j h z) = K.localAt x y i z :=
  Module.DirectLimit.of_f (f:=K.advance x y R) (hij:=h) (x:=z)

theorem local_vanish (i : ℕ) (z : K.Level x y i) (hz : K.localAt x y i z = 0) :
    ∃ j, ∃ h : i ≤ j, K.step x y i j h z = 0 := by
  let : DirectedSystem (K.Level x y) (fun ⦃i j⦄ h => K.advance x y R i j h) := K.directed x y
  exact Module.DirectLimit.of.zero_exact (f:=K.advance x y R) hz

def bottom : K.LocalHomology x y →ₗ[R] (T ⧸ K.d.range) :=
  Module.DirectLimit.lift R ℕ _ _ (fun i => K.augmentation (x^i) (y^i)) (by
    intro i j h z
    obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl)

theorem bottom_local (i : ℕ) (z : K.Level x y i) :
    K.bottom x y (K.localAt x y i z) = K.augmentation (x^i) (y^i) z := by
  unfold bottom localAt into
  rw [Module.DirectLimit.lift_of]

def zeroFace (i : ℕ) : K.near x y 0 i →ₗ[R] K.cycles (x^i) (y^i) where
  toFun z := ⟨(0,z.val),(K.near_zero x y i _).mp z.property⟩
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add _).symm rfl)
  map_smul' _ _ := Subtype.ext (Prod.ext (smul_zero _).symm rfl)

def boundaryAt (i : ℕ) : K.HOne x y 0 i →ₗ[R] K.Level x y i :=
  (K.relations x y 0 i).mapQ (K.bounds (x^i) (y^i)) (K.zeroFace x y i) (by
    intro z hz
    have h : z.val ∈ K.discarded x y 0 i := hz
    obtain ⟨_,⟨⟨u,v,w⟩,rfl⟩,_,⟨b,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    rw [lsmul_apply,zero_smul,add_zero] at e
    change K.Boundary _ _ 0 z.val.1 z.val.2.1 z.val.2.2
    rw [← e]
    refine ⟨0,u,v,-w,(map_zero _).symm,?_,?_,?_⟩
    · rw [smul_zero,zero_add];rfl
    · rw [smul_zero,zero_add];rfl
    rw [map_neg,← sub_eq_add_neg]
    rfl)

theorem boundaryAt_mk (i : ℕ) (z : K.near x y 0 i) :
    K.boundaryAt x y i (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (K.zeroFace x y i z) := rfl

theorem commute_level (i j : ℕ) (h : i ≤ j) (z : K.HOne x y 0 i) :
    K.boundaryAt x y j (K.pushOne x y 0 i j h z) =
      K.step x y i j h (K.boundaryAt x y i z) := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [pushOne_mk,boundaryAt_mk,boundaryAt_mk,step_mk]
  congr 1
  apply Subtype.ext
  change ((0:T),shift x y (j-i) w.val) = _
  simp only [transition,zeroFace,shift,LinearMap.coe_mk,AddHom.coe_mk,nextPair_det]
  simp [nextPair]

def connect : K.OpenOne x y 0 →ₗ[R] K.LocalHomology x y :=
  Module.DirectLimit.lift R ℕ _ _ (fun i => (K.localAt x y i).comp (K.boundaryAt x y i))
    (fun i j h z => by rw [comp_apply,commute_level,at_step,comp_apply])

theorem connect_value (i : ℕ) (z : K.HOne x y 0 i) :
    K.connect x y (K.oneAt x y 0 i z) = K.localAt x y i (K.boundaryAt x y i z) := by
  unfold connect oneAt
  rw [Module.DirectLimit.lift_of,comp_apply]

theorem connect_kernel : Function.Exact (K.restrictOne x y) (K.connect x y) := by
  intro z
  constructor
  · intro h
    obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 z
    rw [connect_value] at h
    obtain ⟨j,g,hg⟩ := K.local_vanish x y i _ h
    rw [← commute_level,pushOne_mk,boundaryAt_mk,Submodule.Quotient.mk_eq_zero] at hg
    rw [← K.one_same x y 0 i j g w]
    exact K.global_to_open x y j _ hg
  rintro ⟨u,rfl⟩
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [restrict_value _ _ _ 0,connect_value,boundaryAt_mk]
  have ht : K.zeroFace x y 0 (K.enter x y 0 r) ∈ K.bounds (x^0) (y^0) := by
    refine ⟨r.val,0,0,0,Eq.symm r.property,?_,?_,?_⟩
    · rw [map_zero,add_zero];rfl
    · rw [map_zero,add_zero];rfl
    rw [map_zero,smul_zero,smul_zero,sub_zero,zero_add]
    rfl
  rw [(Submodule.Quotient.mk_eq_zero _).mpr ht,map_zero]

theorem bottom_kernel : Function.Exact (K.connect x y) (K.bottom x y) := by
  intro t
  constructor
  · intro h
    obtain ⟨i,z,hz⟩ := K.representative x y R t
    change K.localAt x y i (Submodule.Quotient.mk z) = t at hz
    rw [← hz,bottom_local] at h
    have hc := LinearMap.mem_ker.mpr h
    rw [← exact_support] at hc
    obtain ⟨⟨w,hw⟩,hc⟩ := hc
    have he : w.val.1 = 0 := hw
    let a : K.near x y 0 i :=
      ⟨w.val.2,(K.near_zero x y i _).mpr (by rw [← he]; exact w.property)⟩
    have hg : K.zeroFace x y i a = w := Subtype.ext (Prod.ext he.symm rfl)
    refine ⟨K.oneAt x y 0 i (Submodule.Quotient.mk a),?_⟩
    change Submodule.Quotient.mk w = Submodule.Quotient.mk z at hc
    rw [connect_value,boundaryAt_mk,hg,hc,hz]
  rintro ⟨v,rfl⟩
  obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 v
  rw [connect_value,bottom_local,boundaryAt_mk]
  exact map_zero K.d.range.mkQ

theorem support_row :
    Function.Exact (K.restrictOne x y) (K.connect x y) ∧
    Function.Exact (K.connect x y) (K.bottom x y) ∧
    Function.Exact (K.bottom x y) (K.openRestriction x y) := by
  refine ⟨K.connect_kernel x y,K.bottom_kernel x y,?_⟩
  exact K.restriction_image x y
    (fun i z => K.localAt x y i (Submodule.Quotient.mk z)) (K.bottom x y)
    (fun i z => K.bottom_local x y i (Submodule.Quotient.mk z)) (K.representative x y R)

end Support.Low
end
