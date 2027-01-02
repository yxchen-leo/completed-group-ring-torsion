module

public import BasisMoves

/-!
A unimodular change of generators lifts to an invertible matrix over
the coefficient ring. It intertwines the full Koszul forms and reduces
to the given integral coordinates on the diagonal.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal
open Module BasisMoves
variable {R S G I J : Type} [CommRing R] [CommRing S] [AddCommGroup G]
    [Fintype J] (b : Basis J ℤ G) (δ : G → R) (μ : R →+* S)
    (hz : δ 0 = 0)
    (ha : ∀ x y, δ (x+y) = δ x + (δ x + 1) * δ y)
    (hm : ∀ x, μ (δ x) = 0)

def Marked (c : Basis I ℤ G) : Prop :=
  ∃ w : Basis I R (J → R), (∀ i, form (δ ∘ b) (w i) = δ (c i)) ∧
    ∀ i, (vectors μ).map (w i) = coords b S (c i)

include hz ha hm

theorem switch_sign (x : G) : ∃ s : Rˣ, (s:R) * δ x = δ (-x) ∧ μ s = -1 := by
  have hi := ha (-x) x
  rw [neg_add_cancel,hz] at hi
  have ht : IsUnit (δ (-x) + 1) := by
    apply IsUnit.of_mul_eq_one (δ x + 1)
    linear_combination -hi
  refine ⟨-ht.unit,?_,?_⟩
  · change -(δ (-x) + 1) * δ x = δ (-x)
    linear_combination hi
  change μ (-(δ (-x) + 1)) = _
  rw [map_neg,map_add,hm,map_one,zero_add]

theorem change_entry (x y : G) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ r : R, δ x + r * δ y = δ (x + s • y) ∧ μ r = (s:S) := by
  rcases hs with rfl|rfl
  · exact ⟨δ x + 1,by rw [one_smul,ha],by rw [map_add,hm,map_one,zero_add,Int.cast_one]⟩
  obtain ⟨u,hu,hv⟩ := switch_sign δ μ hz ha hm y
  exact ⟨(δ x + 1) * u,by rw [neg_one_smul,ha,mul_assoc,hu],
    by rw [map_mul,map_add,hm,hv,map_one,zero_add,one_mul,Int.cast_neg,Int.cast_one]⟩

theorem marked_shear {c : Basis J ℤ G} (hc : Marked b δ μ c)
    {i j : J} (h : i ≠ j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Marked b δ μ (shear c h s) := by
  obtain ⟨w,hw,hw'⟩ := hc
  obtain ⟨r,hr,hm'⟩ := change_entry δ μ hz ha hm (c i) (c j) s hs
  refine ⟨shear w h r,fun k => ?_,fun k => ?_⟩
  · by_cases hk : k = i
    · rw [hk,shear_at,shear_at,map_add,map_smul,hw,hw,smul_eq_mul,hr]
    rw [shear_other _ _ _ hk,shear_other _ _ _ hk,hw]
  by_cases hk : k = i
  · rw [hk,shear_at,shear_at,map_add,map_add,(vectors μ).smul,hw',hw',map_zsmul,
      hm',Int.cast_smul_eq_zsmul]
  rw [shear_other _ _ _ hk,shear_other _ _ _ hk,hw']

open scoped Classical

theorem marked_neg {c : Basis J ℤ G} (hc : Marked b δ μ c) (i : J) :
    ∃ t : Basis J ℤ G, Marked b δ μ t ∧ t i = -c i ∧ ∀ j, j ≠ i → t j = c j := by
  obtain ⟨w,hw,hw'⟩ := hc
  obtain ⟨s,hs,hu⟩ := switch_sign δ μ hz ha hm (c i)
  let t := c.unitsSMul (fun j => if j = i then (-1 : ℤˣ) else 1)
  have ht : t i = -c i := by simp [t,Basis.unitsSMul_apply,Units.smul_def]
  have hq (j : J) (hj : j ≠ i) : t j = c j := by simp [t,Basis.unitsSMul_apply,hj]
  refine ⟨t,⟨w.unitsSMul (fun j => if j = i then s else 1),fun j => ?_,fun j => ?_⟩,ht,hq⟩
  · by_cases hj : j = i
    · rw [hj,ht,Basis.unitsSMul_apply,ite_eq_left rfl,Units.smul_def,map_smul,smul_eq_mul,hw,hs]
    rw [hq j hj,Basis.unitsSMul_apply,ite_eq_right hj,one_smul,hw]
  by_cases hj : j = i
  · rw [hj,ht,Basis.unitsSMul_apply,ite_eq_left rfl,Units.smul_def,(vectors μ).smul,
      hu,neg_one_smul,hw',map_neg]
  rw [hq j hj,Basis.unitsSMul_apply,ite_eq_right hj,one_smul,hw']

omit hz ha hm in
theorem marked_permute {c : Basis J ℤ G} (hc : Marked b δ μ c) (e : J ≃ I) :
    Marked b δ μ (c.reindex e) := by
  obtain ⟨w,hw,hw'⟩ := hc
  refine ⟨w.reindex e,fun i => ?_, fun i => ?_⟩
  · rw [Basis.reindex_apply,Basis.reindex_apply,hw]
  rw [Basis.reindex_apply,Basis.reindex_apply,hw']

open DiagonalRegular

theorem marked_all [Fintype I] (c : Basis I ℤ G) : Marked b δ μ c := by
  have HB : Marked b δ μ b := by
    refine ⟨Pi.basisFun R J,fun i => form_basis (δ ∘ b) i,fun i => ?_⟩
    rw [vector_basis,coords,Basis.constr_basis]
  let e : I ≃ J := Fintype.equivOfCardEq ((finrank_eq_card_basis c).symm.trans
    (finrank_eq_card_basis b))
  have H : Marked b δ μ (c.reindex e) :=
    basis_induction (Marked b δ μ) (c.reindex e)
      (fun _ h => marked_shear b δ μ hz ha hm h) (fun _ h => marked_neg b δ μ hz ha hm h)
      (fun _ h => marked_permute b δ μ h) ⟨b,HB⟩
  have he : (c.reindex e).reindex e.symm = c := by ext; simp [Basis.reindex_apply]
  rw [← he]
  exact marked_permute b δ μ H e.symm

theorem marked_equiv [Fintype I] (c : Basis I ℤ G) :
    ∃ φ : (I → R) ≃ₗ[R] (J → R), (form (δ ∘ b)).comp φ.toLinearMap = form (δ ∘ c) ∧
      ∀ i, (vectors μ).map (φ (Pi.basisFun R I i)) = coords b S (c i) := by
  obtain ⟨w,hw,hw'⟩ := marked_all b δ μ hz ha hm c
  refine ⟨(Pi.basisFun R I).equiv w (Equiv.refl I),?_,fun i => ?_⟩
  · refine (Pi.basisFun R I).ext (fun i => ?_)
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,Basis.equiv_apply,Equiv.refl_apply,hw,form_basis]
    rfl
  rw [Basis.equiv_apply,Equiv.refl_apply,hw']

end SeriesLocal
end
