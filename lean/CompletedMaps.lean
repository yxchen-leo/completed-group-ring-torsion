module

public import TensorUniversal
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Maps on completed group algebras controlled by finite quotients
-/

@[expose] public section

namespace CompletedMaps
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]

/-- Carrier of the inverse limit in the statement. -/
abbrev C (R G : Type) [CommRing R] [Group G] [TopologicalSpace G] := ↥(Completed R G)

abbrev ON (G : Type) [Group G] [TopologicalSpace G] := OpenNormalSubgroup G

def proj (R : Type) [CommRing R] (U : ON G) : C R G →ₐ[R] Stage R U where
  toFun z := z.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem compatible {U W : ON G} (h : U ≤ W) (z : C R G) :
    transition R h (proj R U z) = proj R W z := z.property U W h

theorem proj_element (U : ON G) (x : G) :
    proj R U (groupElement R x) = MonoidAlgebra.of R _ (QuotientGroup.mk' U.toSubgroup x) := rfl

def FiniteAt (f : C R G → V) : Prop :=
  ∃ U : ON G, ∀ x y : C R G, proj R U x = proj R U y → f x = f y

theorem coarser {U W : ON G} (h : U ≤ W) {x y : C R G}
    (hxy : proj R U x = proj R U y) : proj R W x = proj R W y :=
  (compatible h x).symm.trans ((congrArg (transition R h) hxy).trans (compatible h y))

theorem stage_agreement (f g : C R G →ₗ[R] V)
    (he : ∀ a, f (groupElement R a) = g (groupElement R a)) (U : ON G) (z : Stage R U) :
    ∃ x, proj R U x = z ∧ f x = g x := by
  induction z using MonoidAlgebra.induction_on with
  | of a =>
    exact (QuotientGroup.mk_surjective a).elim fun x hx =>
      ⟨groupElement R x,congrArg (MonoidAlgebra.of R _) hx,he x⟩
  | add a b ha hb =>
    exact ha.elim fun x hx => hb.elim fun y hy =>
      ⟨x+y,(map_add _ _ _).trans (congrArg₂ (· + ·) hx.1 hy.1),
        (map_add f x y).trans ((congrArg₂ (· + ·) hx.2 hy.2).trans (map_add g x y).symm)⟩
  | smul r a ha =>
    exact ha.elim fun x hx => ⟨r • x,(map_smul _ _ _).trans (congrArg (r • ·) hx.1),
      (map_smul f r x).trans ((congrArg (r • ·) hx.2).trans (map_smul g r x).symm)⟩

/-- Equality on group elements suffices for finite-level maps. -/
theorem linear_ext {f g : C R G →ₗ[R] V} (hf : FiniteAt f) (hg : FiniteAt g)
    (h : ∀ a, f (groupElement R a) = g (groupElement R a)) (x : C R G) : f x = g x :=
  hf.elim fun U hU => hg.elim fun W hW =>
    (stage_agreement f g h (U ⊓ W) (proj R (U ⊓ W) x)).elim fun _ hy =>
      (hU _ _ (coarser inf_le_left hy.1)).symm.trans
        (hy.2.trans (hW _ _ (coarser inf_le_right hy.1)))

/-- Lift a function on a quotient linearly to its ordinary group algebra. -/
def integrate (R : Type) [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    (f : G → V) : MonoidAlgebra R G →ₗ[R] V :=
  (Finsupp.linearCombination R f).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

omit [TopologicalSpace G] in
theorem integrate_of (f : G → V) (a : G) :
    integrate R f (MonoidAlgebra.of R G a) = f a :=
  (Finsupp.linearCombination_single R (v := f) 1 a).trans (one_smul R (f a))

def Controlled (f : G → V) : Prop :=
  ∃ U : ON G, ∀ x y : G, QuotientGroup.mk' U.toSubgroup x =
    QuotientGroup.mk' U.toSubgroup y → f x = f y

theorem linearize (f : G → V) (h : Controlled f) :
    ∃ L : C R G →ₗ[R] V, FiniteAt L ∧ ∀ g, L (groupElement R g) = f g :=
  h.elim fun U hU =>
    ((Function.factorsThrough_iff (f := QuotientGroup.mk' U.toSubgroup) f).mp
      (fun {x y} => hU x y)).elim fun F hF =>
      ⟨(integrate R F).comp (proj R U).toLinearMap,
        ⟨U,fun _ _ eq => congrArg (integrate R F) eq⟩,
        fun x => (integrate_of (R := R) F (QuotientGroup.mk' U.toSubgroup x)).trans
          (congrFun hF x).symm⟩

def Tracks (F : C R G → C R H) : Prop :=
  ∀ U : ON H, FiniteAt fun x => proj R U (F x)

theorem tracks_id : Tracks (fun x : C R G => x) := fun U => ⟨U,fun _ _ h => h⟩

theorem Tracks.comp {F : C R G → C R H} {L : C R H → C R K} (hl : Tracks L)
    (hf : Tracks F) : Tracks fun x => L (F x) :=
  fun U => (hl U).elim fun W hw => (hf W).elim fun T ht =>
    ⟨T,fun _ _ he => hw _ _ (ht _ _ he)⟩

theorem tracks_left (a : C R G) : Tracks (fun x => a*x) :=
  fun U => ⟨U,fun x y h => (map_mul (proj R U) a x).trans
    ((congrArg (proj R U a * ·) h).trans (map_mul (proj R U) a y).symm)⟩

theorem tracks_right (a : C R G) : Tracks (fun x => x*a) :=
  fun U => ⟨U,fun x y h => (map_mul (proj R U) x a).trans
    ((congrArg (· * proj R U a) h).trans (map_mul (proj R U) y a).symm)⟩

theorem maps_ext {F L : C R G →ₗ[R] C R H} (hf : Tracks F) (hl : Tracks L)
    (h : ∀ a, F (groupElement R a) = L (groupElement R a)) (x : C R G) : F x = L x :=
  Subtype.ext (funext fun U => linear_ext
    (f := (proj R U).toLinearMap.comp F) (g := (proj R U).toLinearMap.comp L)
    (hf U) (hl U) (fun a => congrArg (proj R U) (h a)) x)

theorem extend (f : G → C R H) (hf : ∀ U : ON H, Controlled (fun x => proj R U (f x))) :
    ∃ F : C R G →ₗ[R] C R H, Tracks F ∧ ∀ x, F (groupElement R x) = f x := by
  choose L hL he using fun U => linearize (R := R) _ (hf U)
  have compat (x : C R G) (U W : ON H) (h : U ≤ W) : transition R h (L U x) = L W x :=
    linear_ext (f := (transition R h).toLinearMap.comp (L U)) (g := L W)
      ((hL U).elim fun T ht => ⟨T,fun a b hab => congrArg (transition R h) (ht a b hab)⟩)
      (hL W) (fun a => (congrArg (transition R h) (he U a)).trans
        ((compatible h (f a)).trans (he W a).symm)) x
  exact ⟨(LinearMap.pi L).codRestrict (Completed R H).toSubmodule compat,
    hL,fun x => Subtype.ext (funext fun U => he U x)⟩

@[simp] theorem element_mul (a b : G) :
    groupElement R (a*b) = groupElement R a * groupElement R b :=
  map_mul (TensorBalance.elementHom R) a b

@[simp] theorem element_one : groupElement R (1 : G) = 1 :=
  map_one (TensorBalance.elementHom R)

theorem left_ext {F L : C R G →ₗ[R] C R H} (hf : Tracks F) (hl : Tracks L)
    {x : C R G} {y : C R H}
    (h : ∀ a, F (x * groupElement R a) = y * L (groupElement R a)) (z : C R G) :
    F (x*z) = y * L z :=
  maps_ext (F := F.comp (LinearMap.mulLeft R x)) (L := (LinearMap.mulLeft R y).comp L)
    (hf.comp (tracks_left x)) ((tracks_left y).comp hl) h z

theorem right_ext {F L : C R G →ₗ[R] C R H} (hf : Tracks F) (hl : Tracks L)
    {x : C R G} {y : C R H}
    (h : ∀ a, F (groupElement R a * x) = L (groupElement R a) * y) (z : C R G) :
    F (z*x) = L z * y :=
  maps_ext (F := F.comp (LinearMap.mulRight R x)) (L := (LinearMap.mulRight R y).comp L)
    (hf.comp (tracks_right x)) ((tracks_right y).comp hl) h z

def preimage (φ : G →* H) (h : Continuous φ) (U : ON H) : ON G :=
  ⟨OpenSubgroup.comap φ h U.toOpenSubgroup, U.isNormal'.comap φ⟩

theorem push_exists (R : Type) [CommRing R] (φ : G →* H) (h : Continuous φ) :
    ∃ F : C R G →ₐ[R] C R H, Tracks F ∧
      ∀ g, F (groupElement R g) = groupElement R (φ g) := by
  have hc : ∀ U : ON H, Controlled (fun x => proj R U (groupElement R (φ x))) := by
    refine fun U => ⟨preimage φ h U, fun x y e => congrArg (MonoidAlgebra.of R _) ?_⟩
    exact congrArg (QuotientGroup.map (preimage φ h U).toSubgroup U.toSubgroup φ
      (fun _ ht => ht)) e
  obtain ⟨F,hF,he⟩ := extend (fun g => groupElement R (φ g)) hc
  refine ⟨AlgHom.ofLinearMap F ?_ ?_,hF,he⟩
  · simpa using he 1
  refine fun x y => left_ext hF hF (x := x) (y := F x) (fun a =>
    right_ext hF hF (x := groupElement R a) (y := F (groupElement R a)) (fun b => ?_) x) y
  rw [← element_mul,he,he,he,map_mul,element_mul]

/-- Pushforward along a continuous group homomorphism. -/
def push (R : Type) [CommRing R] (φ : G →* H) (h : Continuous φ) : C R G →ₐ[R] C R H :=
  (push_exists R φ h).choose

theorem tracks_push (φ : G →* H) (h : Continuous φ) : Tracks (push R φ h) :=
  (push_exists R φ h).choose_spec.1

@[simp] theorem push_element (φ : G →* H) (h : Continuous φ) (g : G) :
    push R φ h (groupElement R g) = groupElement R (φ g) :=
  (push_exists R φ h).choose_spec.2 g

theorem push_split (φ : G →* H) (hφ : Continuous φ) (ψ : H →* G) (hψ : Continuous ψ)
    (hi : Function.LeftInverse ψ φ) (z : C R G) :
    push R ψ hψ (push R φ hφ z) = z :=
  maps_ext (F := (push R ψ hψ).toLinearMap.comp (push R φ hφ).toLinearMap)
    (L := LinearMap.id) ((tracks_push ψ hψ).comp (tracks_push φ hφ)) tracks_id
    (fun g => (congrArg (push R ψ hψ) (push_element φ hφ g)).trans
      ((push_element ψ hψ _).trans (congrArg (groupElement R) (hi g)))) z

variable (U : Subgroup G)

def inc (R : Type) [CommRing R] (U : Subgroup G) : C R U →ₐ[R] C R G :=
  push R U.subtype continuous_subtype_val

theorem tracks_inc : Tracks (inc R U) := tracks_push _ _

@[simp] theorem inc_element (x : U) : inc R U (groupElement R x) = groupElement R (x : G) :=
  push_element U.subtype _ x

open Classical in
def restrictBasis (R : Type) [CommRing R] (U : Subgroup G) (g : G) : C R U :=
  if h : g ∈ U then groupElement R (⟨g,h⟩ : U) else 0

@[simp] theorem restrict_in (x : U) : restrictBasis R U x = groupElement R x := by
  simp only [restrictBasis, x.property, dite_true]

theorem restrict_out {x : G} (h : x ∉ U) : restrictBasis R U x = 0 := by
  simp only [restrictBasis, h, dite_false]

theorem restrict_mul_right (g : G) (x : U) :
    restrictBasis R U (g*x) = restrictBasis R U g * groupElement R x := by
  by_cases h : g ∈ U
  · exact (restrict_in U ((⟨g,h⟩ : U)*x)).trans ((element_mul _ _).trans
      (congrArg (· * groupElement R x) (restrict_in U ⟨g,h⟩).symm))
  · rw [restrict_out U (mt (U.mul_mem_cancel_right x.property).mp h), restrict_out U h, zero_mul]

theorem restrict_mul_left (g : G) (x : U) :
    restrictBasis R U (x*g) = groupElement R x * restrictBasis R U g := by
  by_cases h : g ∈ U
  · exact (restrict_in U (x*(⟨g,h⟩ : U))).trans ((element_mul _ _).trans
      (congrArg (groupElement R x * ·) (restrict_in U ⟨g,h⟩).symm))
  · rw [restrict_out U (mt (U.mul_mem_cancel_left x.property).mp h), restrict_out U h, mul_zero]

variable [IsTopologicalGroup G] [CompactSpace G] (hU : IsOpen (U : Set G))

include hU in
theorem cofinal_in (W : ON U) :
    ∃ T : ON G, T.toSubgroup ≤ W.toSubgroup.map U.subtype := by
  let B : OpenSubgroup G := ⟨W.toSubgroup.map U.subtype,
    hU.isOpenMap_subtype_val _ W.toOpenSubgroup.isOpen⟩
  exact IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (W := (B : Set G)) ⟨B.isClosed,B.isOpen⟩ B.one_mem

include hU in
theorem restrict_control (W : ON U) :
    Controlled (fun x => proj R W (restrictBasis R U x)) := by
  obtain ⟨T,ht⟩ := cofinal_in U hU W
  refine ⟨T, fun x y h => ?_⟩
  obtain ⟨z,hz,ez⟩ := ht (QuotientGroup.eq.mp h)
  dsimp only
  rw [show y = x * (z : G) from (eq_inv_mul_iff_mul_eq.mp ez).symm,
    restrict_mul_right, map_mul, proj_element, show QuotientGroup.mk' W.toSubgroup z = 1
      from (QuotientGroup.eq_one_iff _).mpr hz,
    map_one, mul_one]

/-- Projection onto the summand supported on the open subgroup. -/
def cut (R : Type) [CommRing R] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    C R G →ₗ[R] C R U :=
  (extend (restrictBasis R U) (restrict_control U hU)).choose

theorem tracks_cut : Tracks (cut R U hU) :=
  (extend (restrictBasis R U) (restrict_control U hU)).choose_spec.1

theorem cut_element (x : G) : cut R U hU (groupElement R x) = restrictBasis R U x :=
  (extend (restrictBasis R U) (restrict_control U hU)).choose_spec.2 x

@[simp] theorem cut_in (x : U) : cut R U hU (groupElement R (x : G)) = groupElement R x :=
  (cut_element U hU _).trans (restrict_in U x)

theorem cut_out {x : G} (h : x ∉ U) : cut R U hU (groupElement R x) = 0 :=
  (cut_element U hU _).trans (restrict_out U h)

theorem cut_right (x : U) (z : C R G) :
    cut R U hU (z * groupElement R (x : G)) = cut R U hU z * groupElement R x :=
  right_ext (tracks_cut U hU) (tracks_cut U hU) (fun g =>
    by rw [← element_mul, cut_element, cut_element, restrict_mul_right]) z

theorem cut_left (x : U) (z : C R G) :
    cut R U hU (groupElement R (x : G) * z) = groupElement R x * cut R U hU z :=
  left_ext (tracks_cut U hU) (tracks_cut U hU) (fun g =>
    by rw [← element_mul, cut_element, cut_element, restrict_mul_left]) z

@[simp] theorem cut_inc (x : C R U) : cut R U hU (inc R U x) = x :=
  maps_ext (F := (cut R U hU).comp (inc R U).toLinearMap)
    (L := LinearMap.id) ((tracks_cut U hU).comp (tracks_inc U)) tracks_id
    (fun g => (congrArg (cut R U hU) (inc_element U g)).trans (cut_in U hU g)) x

theorem cut_inc_mul (x : C R U) (z : C R G) :
    cut R U hU (inc R U x * z) = x * cut R U hU z :=
  maps_ext (F := (cut R U hU).comp ((LinearMap.mulRight R z).comp (inc R U).toLinearMap))
    (L := LinearMap.mulRight R (cut R U hU z))
    ((tracks_cut U hU).comp ((tracks_right z).comp (tracks_inc U))) (tracks_right _)
    (fun g => (congrArg (fun a => cut R U hU (a*z)) (inc_element U g)).trans (cut_left U hU g z)) x

theorem cut_mul_inc (z : C R G) (x : C R U) :
    cut R U hU (z * inc R U x) = cut R U hU z * x :=
  maps_ext (F := (cut R U hU).comp ((LinearMap.mulLeft R z).comp (inc R U).toLinearMap))
    (L := LinearMap.mulLeft R (cut R U hU z))
    ((tracks_cut U hU).comp ((tracks_left z).comp (tracks_inc U))) (tracks_left _)
    (fun g => (congrArg (fun a => cut R U hU (z*a)) (inc_element U g)).trans (cut_right U hU g z)) x

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem tracks_sum {ι : Type} (F : ι → C R G →ₗ[R] C R G) (hF : ∀ i, Tracks (F i))
    (s : Finset ι) : Tracks ((∑ i ∈ s, F i) : C R G →ₗ[R] C R G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show Tracks (0 : C R G →ₗ[R] C R G) from
    fun W => ⟨W,fun _ _ _ => rfl⟩)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine fun W => (hF a W).elim fun S hs => (ih W).elim fun T ht =>
      ⟨S ⊓ T,fun x y h => ?_⟩
    simp only [LinearMap.add_apply, map_add, hs x y (coarser inf_le_left h),
      ht x y (coarser inf_le_right h)]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem sum_identity {ι : Type} [Fintype ι] (F : ι → C R G →ₗ[R] C R G)
    (hF : ∀ i, Tracks (F i)) (h : ∀ g : G, ∑ i, F i (groupElement R g) = groupElement R g)
    (x : C R G) : ∑ i, F i x = x :=
  (LinearMap.sum_apply Finset.univ F x).symm.trans
    (maps_ext (F := ∑ i, F i) (L := LinearMap.id) (tracks_sum F hF _) tracks_id
      (fun g => (LinearMap.sum_apply Finset.univ F _).trans (h g)) x)

end

end CompletedMaps
