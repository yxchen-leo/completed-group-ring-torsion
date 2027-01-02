module

public import OpenPair
public import Cosets
public import FiniteExpansion

/-!
Use the translates of the completed algebra of an open subgroup as
a basis, then transport this expansion into two-variable series.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open AllOrders CompletedMaps PlaneAlgebra OMA.S_mo_300445
variable {R G : Type} [CommRing R] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G)

theorem coset_expansion (hU : IsOpen (U : Set G)) [Fintype (G ⧸ U)]
    (s : G ⧸ U → G) (hs : ∀ i, (s i : G ⧸ U) = i) :
    Expansion (inc R U).toRingHom (groupElement R ∘ s) := by
  unfold Expansion
  rw [Function.bijective_iff_existsUnique]
  intro z
  have H (c : G ⧸ U → C R U) :
      ∑ i, (inc R U).toRingHom (c i) * (groupElement R ∘ s) i =
        ∑ i, lput U (s i) (c i) := by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨fun i => lget U hU (s i) z,?_,?_⟩
  · exact (H _).trans (assemble_left U hU s hs z)
  intro c hc
  rw [H] at hc
  funext i
  rw [← hc,map_sum,Finset.sum_eq_single i,lget_put]
  · intro j _ hji
    exact lget_other _ _ (by rw [hs,hs]; exact Ne.symm hji) _
  simp

variable {p : ℕ} [hp : Fact p.Prime] {x y : PadicInt p × PadicInt p}
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)

theorem pair_expansion (h : area x y ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (b : I → A) (f : A →ₐ[D] A),
      Expansion f.toRingHom b ∧
      ∀ i : Bool, f (MvPowerSeries.X i) = direction (if i then y else x) := by
  let H := (inPair x y).range
  have ho := pair_open x y h
  let : Finite (Plane p ⧸ H) := H.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (Plane p ⧸ H)
  obtain ⟨j,hj⟩ := pair_equiv x y h
  let E := (iwasawa p).symm.trans (pushEquivalence D j)
  let f := (iwasawa p).toAlgHom.comp ((inc D H).comp E.toAlgHom)
  have he := coset_expansion (R:=D) H ho Quotient.out Quotient.out_eq
  refine ⟨_,_,_,f,he.transport E.toRingEquiv (iwasawa p).toRingEquiv,?_⟩
  intro i
  rw [← axis_parameter p i,direction,map_sub,map_one,direction]
  congr 1
  let z : Plane p := .ofAdd (coordAxis p i)
  change iwasawa p (inc D H (push D j.toMulEquiv.toMonoidHom j.continuous
    ((iwasawa p).symm (iwasawa p (groupElement D z))))) = _
  rw [AlgEquiv.symm_apply_apply]
  refine (congrArg (fun v => iwasawa p (inc D H v))
    (push_element j.toMulEquiv.toMonoidHom j.continuous z)).trans ?_
  change iwasawa p (inc D H (groupElement D (j z))) = _
  rw [inc_element]
  have hz : (j z).val = .ofAdd (if i then y else x) := by
    rw [hj]
    apply Multiplicative.toAdd.injective
    change twoColumns x y (coordAxis p i) = if i then y else x
    cases i <;> simp [coordAxis,twoColumns]
  exact congrArg (fun v : Plane p => iwasawa p (groupElement D v)) hz

end PlaneDiagonal
end
