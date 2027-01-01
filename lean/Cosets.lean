module

public import CompletedMaps

/-!
# Coset decompositions at the level of completed group rings
-/

@[expose] public section

namespace CompletedMaps
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]
variable (U : Subgroup G) [IsTopologicalGroup G] [CompactSpace G] (hU : IsOpen (U : Set G))

/-- Left cosets xU and right cosets Ux⁻¹ use the same index. -/
def lput (x : G) : C R U →ₗ[R] C R G :=
  (LinearMap.mulLeft R (groupElement R x)).comp (inc R U).toLinearMap

def rput (x : G) : C R U →ₗ[R] C R G :=
  (LinearMap.mulRight R (groupElement R x⁻¹)).comp (inc R U).toLinearMap

include hU in
def lget (x : G) : C R G →ₗ[R] C R U :=
  (cut R U hU).comp (LinearMap.mulLeft R (groupElement R x⁻¹))

include hU in
def rget (x : G) : C R G →ₗ[R] C R U :=
  (cut R U hU).comp (LinearMap.mulRight R (groupElement R x))

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem tracks_lput (x : G) : Tracks (lput (R := R) U x) :=
  (tracks_left _).comp (tracks_inc U)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem tracks_rput (x : G) : Tracks (rput (R := R) U x) :=
  (tracks_right _).comp (tracks_inc U)

theorem tracks_lget (x : G) : Tracks (lget (R := R) U hU x) :=
  (tracks_cut U hU).comp (tracks_left _)

theorem tracks_rget (x : G) : Tracks (rget (R := R) U hU x) :=
  (tracks_cut U hU).comp (tracks_right _)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem lput_apply (x : G) (a : C R U) : lput U x a = groupElement R x * inc R U a := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem rput_apply (x : G) (a : C R U) : rput U x a = inc R U a * groupElement R x⁻¹ := rfl

theorem lget_apply (x : G) (a : C R G) :
    lget U hU x a = cut R U hU (groupElement R x⁻¹ * a) := rfl

theorem rget_apply (x : G) (a : C R G) :
    rget U hU x a = cut R U hU (a * groupElement R x) := rfl

@[simp] theorem lget_put (x : G) (a : C R U) :
    lget U hU x (lput U x a) = a := by
  rw [lget_apply,lput_apply,← mul_assoc,← element_mul,inv_mul_cancel,element_one,one_mul,cut_inc]

@[simp] theorem rget_put (x : G) (a : C R U) :
    rget U hU x (rput U x a) = a := by
  rw [rget_apply,rput_apply,mul_assoc,← element_mul,inv_mul_cancel,element_one,mul_one,cut_inc]

theorem lget_other {x y : G} (h : (x : G ⧸ U) ≠ (y : G ⧸ U)) (a : C R U) :
    lget U hU x (lput U y a) = 0 := by
  rw [lget_apply,lput_apply,← mul_assoc,← element_mul,cut_mul_inc,
    cut_out U hU (mt QuotientGroup.eq.mpr h),zero_mul]

theorem rget_other {x y : G} (h : (x : G ⧸ U) ≠ (y : G ⧸ U)) (a : C R U) :
    rget U hU x (rput U y a) = 0 := by
  rw [rget_apply,rput_apply,mul_assoc,← element_mul,cut_inc_mul,
    cut_out U hU (mt QuotientGroup.eq.mpr h.symm),mul_zero]

theorem inc_cut_in {g : G} (hg : g ∈ U) :
    inc R U (cut R U hU (groupElement R g)) = groupElement R g :=
  (congrArg (inc R U) (cut_in U hU ⟨g,hg⟩)).trans (inc_element U ⟨g,hg⟩)

theorem lput_element {x g : G} (h : (x : G ⧸ U) = (g : G ⧸ U)) :
    lput U x (lget U hU x (groupElement R g)) = groupElement R g := by
  rw [lput_apply,lget_apply,← element_mul,inc_cut_in U hU (QuotientGroup.eq.mp h),
    ← element_mul,mul_inv_cancel_left]

theorem rput_element {x g : G} (h : (x : G ⧸ U) = ((g⁻¹ : G) : G ⧸ U)) :
    rput U x (rget U hU x (groupElement R g)) = groupElement R g := by
  rw [rput_apply,rget_apply,← element_mul,
    inc_cut_in U hU (show g*x ∈ U by simpa only [inv_inv] using QuotientGroup.eq.mp h.symm),
    ← element_mul,mul_inv_cancel_right]

theorem lget_zero {x g : G} (h : (x : G ⧸ U) ≠ (g : G ⧸ U)) :
    lget U hU x (groupElement R g) = 0 := by
  rw [lget_apply,← element_mul,cut_out U hU (mt QuotientGroup.eq.mpr h)]

theorem rget_zero {x g : G} (h : (x : G ⧸ U) ≠ ((g⁻¹ : G) : G ⧸ U)) :
    rget U hU x (groupElement R g) = 0 := by
  rw [rget_apply,← element_mul,cut_out U hU
    (show g*x ∉ U by simpa only [inv_inv] using mt QuotientGroup.eq.mpr h.symm)]

theorem assemble_left [Fintype (G ⧸ U)] (s : G ⧸ U → G) (hs : ∀ i, (s i : G ⧸ U) = i)
    (z : C R G) : ∑ i, lput U (s i) (lget U hU (s i) z) = z := by
  refine sum_identity (fun i => (lput U (s i)).comp (lget U hU (s i)))
    (fun i => (tracks_lput U (s i)).comp (tracks_lget U hU (s i))) (fun g => ?_) z
  rw [Finset.sum_eq_single_of_mem (g : G ⧸ U) (Finset.mem_univ _), LinearMap.comp_apply,
    lput_element U hU (hs _)]
  exact fun i _ hi =>
    (congrArg (lput U (s i)) (lget_zero U hU ((hs i).trans_ne hi))).trans (map_zero _)

theorem assemble_right [Fintype (G ⧸ U)] (s : G ⧸ U → G) (hs : ∀ i, (s i : G ⧸ U) = i)
    (z : C R G) : ∑ i, rput U (s i) (rget U hU (s i) z) = z := by
  refine sum_identity (fun i => (rput U (s i)).comp (rget U hU (s i)))
    (fun i => (tracks_rput U (s i)).comp (tracks_rget U hU (s i))) (fun g => ?_) z
  rw [Finset.sum_eq_single_of_mem ((g⁻¹ : G) : G ⧸ U) (Finset.mem_univ _), LinearMap.comp_apply,
    rput_element U hU (hs _)]
  exact fun i _ hi =>
    (congrArg (rput U (s i)) (rget_zero U hU ((hs i).trans_ne hi))).trans (map_zero _)

omit [CompactSpace G] [IsTopologicalGroup G] in
include hU in
theorem dense_intersection (Γ : Subgroup G) (hΓ : Dense (Γ : Set G)) :
    Dense (Γ.comap U.subtype : Set U) := hΓ.preimage hU.isOpenMap_subtype_val

omit [CompactSpace G] in
include hU in
theorem representatives (Γ : Subgroup G) (hΓ : Dense (Γ : Set G)) :
    ∃ s : G ⧸ U → G, (∀ i, (s i : G ⧸ U) = i) ∧ ∀ i, s i ∈ Γ := by
  have := QuotientGroup.discreteTopology hU
  have h (i : G ⧸ U) : ∃ x ∈ Γ, (x : G ⧸ U) = i :=
    hΓ.exists_mem_open ((isOpen_discrete ({i} : Set (G ⧸ U))).preimage
      (QuotientGroup.continuous_mk (N := U)))
      ((QuotientGroup.mk_surjective i).elim fun x hx => ⟨x,hx⟩)
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec.2,fun i => (h i).choose_spec.1⟩

omit [CompactSpace G] [IsTopologicalGroup G] [TopologicalSpace G] in
theorem change_rep {Γ : Subgroup G} {s : G ⧸ U → G} (hs : ∀ i, (s i : G ⧸ U) = i)
    (hΓ : ∀ i, s i ∈ Γ) {γ : G} (hγ : γ ∈ Γ) (i : G ⧸ U) :
    ∃ u : U, (u : G) ∈ Γ ∧ γ * s i = s (γ • i) * u :=
  let he : (s (γ • i) : G ⧸ U) = ↑(γ * s i) :=
    (hs _).trans (congrArg (γ • ·) (hs i).symm)
  ⟨⟨(s (γ • i))⁻¹ * (γ * s i),QuotientGroup.eq.mp he⟩,
   Γ.mul_mem (Γ.inv_mem (hΓ _)) (Γ.mul_mem hγ (hΓ _)),
   (mul_inv_cancel_left _ _).symm⟩

theorem rget_left (x : G) (u : U) (a : C R G) :
    rget U hU x (groupElement R (u:G) * a) = groupElement R u * rget U hU x a := by
  rw [rget_apply,rget_apply,mul_assoc,cut_left]

theorem lget_right (x : G) (u : U) (a : C R G) :
    lget U hU x (a * groupElement R (u:G)) = lget U hU x a * groupElement R u := by
  rw [lget_apply,lget_apply,← mul_assoc,cut_right]

omit [CompactSpace G] [IsTopologicalGroup G] in
theorem rput_left (x : G) (u : U) (a : C R U) :
    rput U x (groupElement R u * a) = groupElement R (u:G) * rput U x a := by
  rw [rput_apply,rput_apply,map_mul,inc_element,mul_assoc]

omit [CompactSpace G] [IsTopologicalGroup G] in
theorem lput_right (x : G) (u : U) (a : C R U) :
    lput U x (a * groupElement R u) = lput U x a * groupElement R (u:G) := by
  rw [lput_apply,lput_apply,map_mul,inc_element,mul_assoc]

theorem rget_move {x y γ : G} {u : U} (h : γ*x = y*u) (a : C R G) :
    rget U hU x (a * groupElement R γ) = rget U hU y a * groupElement R u := by
  rw [rget_apply,rget_apply,mul_assoc,← element_mul,h,element_mul,← mul_assoc,cut_right]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem translate_move {x y γ : G} {u : U} (h : γ*x = y*u) (a : C R G) :
    groupElement R y⁻¹ * (groupElement R γ * a) =
      groupElement R (u:G) * (groupElement R x⁻¹ * a) := by
  have he : y⁻¹ * γ = (u:G) * x⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr ((mul_assoc _ _ _).trans (inv_mul_eq_iff_eq_mul.mpr h))
  rw [← mul_assoc, ← element_mul, he, element_mul, mul_assoc]

end

end CompletedMaps
