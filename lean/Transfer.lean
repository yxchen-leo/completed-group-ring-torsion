module

public import OpenSubgroups

/-!
# Algebraic transfer along finite-index inclusions
-/

@[expose] public section

namespace CompletedMaps
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]
attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000
variable (Δ : Subgroup G) (Λ : Subgroup Δ)

def project (Γ : Subgroup G) (h : Γ ≤ Δ) : T R Γ →ₗ[R] T R Δ :=
  lift Γ (pair R Δ) (fun _ hg => pair_bal Δ (h hg))

theorem project_pair (Γ : Subgroup G) (h : Γ ≤ Δ) (a b : C R G) :
    project Δ Γ h (pair R Γ a b) = pair R Δ a b := rfl

omit [TopologicalSpace G] in
theorem below : Λ.map Δ.subtype ≤ Δ := fun _ ⟨g,_,e⟩ => e ▸ g.property

def termMap (x : Δ) : C R G →ₗ[R] C R G →ₗ[R] T R (Λ.map Δ.subtype) :=
  (pair R (Λ.map Δ.subtype)).compl₁₂ (LinearMap.mulRight R (groupElement R (x : G)))
    (LinearMap.mulLeft R (groupElement R (x : G)⁻¹))

theorem termMap_apply (x : Δ) (a b : C R G) :
    termMap Δ Λ x a b = pair R (Λ.map Δ.subtype) (a * groupElement R (x : G))
      (groupElement R (x : G)⁻¹ * b) := rfl

theorem term_move {g x y : Δ} {u : Λ} (h : g*x = y*(u : Δ)) (a b : C R G) :
    termMap Δ Λ x (a * groupElement R (g : G)) b =
      termMap Δ Λ y a (groupElement R (g : G) * b) := by
  have he : (g : G)*(x : G) = (y : G) * ((u : Δ) : G) := congrArg Subtype.val h
  rw [termMap_apply, termMap_apply, mul_assoc, ← element_mul, he, element_mul, ← mul_assoc,
    pair_bal (Λ.map Δ.subtype) (g := ((u : Δ) : G)) ⟨(u : Δ),u.property,rfl⟩,
    translate_move (Λ.map Δ.subtype) (u := ⟨((u : Δ) : G), (show ((u : Δ) : G) ∈
      Λ.map Δ.subtype from ⟨(u : Δ),u.property,rfl⟩)⟩) he b]

theorem term_congr {x y : Δ} (h : (x : Δ ⧸ Λ) = (y : Δ ⧸ Λ)) (a b : C R G) :
    termMap Δ Λ x a b = termMap Δ Λ y a b := by
  simpa only [Subgroup.coe_one, element_one, mul_one, one_mul] using
    term_move Δ Λ (g := 1) (x := x) (y := y)
      (u := ⟨y⁻¹ * x, QuotientGroup.eq.mp h.symm⟩)
      ((one_mul x).trans (mul_inv_cancel_left y x).symm) a b

variable [Fintype (Δ ⧸ Λ)] (s : Δ ⧸ Λ → Δ) (hs : ∀ i, (s i : Δ ⧸ Λ) = i)

def transferSum : C R G →ₗ[R] C R G →ₗ[R] T R (Λ.map Δ.subtype) :=
  ∑ i, termMap Δ Λ (s i)

theorem transferSum_apply (a b : C R G) :
    transferSum Δ Λ s a b = ∑ i, termMap Δ Λ (s i) a b := by
  simp only [transferSum, LinearMap.sum_apply]

include hs in
theorem transferSum_bal : Balanced Δ (transferSum (R := R) Δ Λ s) :=
  fun g hg a b => (transferSum_apply Δ Λ s _ _).trans
    ((Fintype.sum_equiv (MulAction.toPerm (⟨g,hg⟩ : Δ)) _
      (fun j => termMap Δ Λ (s j) a (groupElement R g * b))
      (fun j => (change_rep Λ hs (Γ := ⊤) (fun _ => trivial)
        (γ := (⟨g,hg⟩ : Δ)) trivial j).elim fun _ h => term_move Δ Λ h.2 a b)).trans
      (transferSum_apply Δ Λ s _ _).symm)

def transfer : T R Δ →ₗ[R] T R (Λ.map Δ.subtype) :=
  lift _ (transferSum Δ Λ s) (transferSum_bal Δ Λ s hs)

theorem transfer_pair (a b : C R G) :
    transfer Δ Λ s hs (pair R Δ a b) = ∑ i, termMap Δ Λ (s i) a b :=
  transferSum_apply Δ Λ s a b

theorem transfer_independent (t : Δ ⧸ Λ → Δ) (ht : ∀ i, (t i : Δ ⧸ Λ) = i) :
    transfer (R := R) Δ Λ s hs = transfer Δ Λ t ht :=
  LinearMap.ext (tensor_ext Δ _ _ fun a b => (transfer_pair Δ Λ s hs a b).trans
    ((Finset.sum_congr rfl fun i _ => term_congr Δ Λ ((hs i).trans (ht i).symm) a b).trans
      (transfer_pair Δ Λ t ht a b).symm))

omit [Fintype (Δ ⧸ Λ)] in
theorem project_term (g : Δ) (a b : C R G) :
    project Δ _ (below Δ Λ) (termMap Δ Λ g a b) = pair R Δ a b := by
  rw [termMap_apply,project_pair,pair_bal Δ g.property,← mul_assoc,← element_mul,
    mul_inv_cancel,element_one,one_mul]

theorem project_transfer_pair (a b : C R G) :
    project Δ _ (below Δ Λ) (transfer Δ Λ s hs (pair R Δ a b)) =
      Fintype.card (Δ ⧸ Λ) • pair R Δ a b := by
  simp only [transfer_pair, map_sum, project_term, Finset.sum_const, Finset.card_univ]

/-- Section 6.1. The composition is the index even without commutativity. -/
theorem project_transfer (z : T R Δ) :
    project Δ _ (below Δ Λ) (transfer Δ Λ s hs z) = Fintype.card (Δ ⧸ Λ) • z :=
  pair_induction Δ (P := fun t => project Δ _ (below Δ Λ)
    (transfer Δ Λ s hs t) = Fintype.card (Δ ⧸ Λ) • t) z (project_transfer_pair Δ Λ s hs)
    (fun x y hx hy =>
      (congrArg (project Δ _ (below Δ Λ)) (map_add (transfer Δ Λ s hs) x y)).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (smul_add _ x y).symm)))

variable [IsTopologicalGroup G]

omit [Fintype (Δ ⧸ Λ)] in
theorem closure_open [Finite (Δ ⧸ Λ)] (hd : Dense (Δ : Set G)) :
    IsOpen ((Λ.map Δ.subtype).topologicalClosure : Set G) := by
  let U := (Λ.map Δ.subtype).topologicalClosure
  let A (i : Δ ⧸ Λ) := {g : G | (i.out : G)⁻¹ * g ∈ U}
  have h : (Δ : Set G) ⊆ ⋃ i, A i := fun g hg =>
    let x : Δ := ⟨g, hg⟩
    Set.mem_iUnion.mpr ⟨(x : Δ ⧸ Λ), (Λ.map Δ.subtype).le_topologicalClosure
      ⟨(x : Δ ⧸ Λ).out⁻¹ * x, QuotientGroup.eq.mp (QuotientGroup.out_eq' _), rfl⟩⟩
  have hc : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite fun i =>
    (Λ.map Δ.subtype).isClosed_topologicalClosure.preimage
      (continuous_const.mul continuous_id : Continuous fun g : G => (i.out : G)⁻¹ * g)
  have hs : Function.Surjective (fun i : Δ ⧸ Λ => ((i.out : G) : G ⧸ U)) :=
    fun j => (Set.mem_iUnion.mp (closure_minimal h hc (hd j.out))).imp fun i hi =>
      (QuotientGroup.eq.mpr hi).trans (QuotientGroup.out_eq' j)
  exact letI := Finite.of_surjective _ hs
        letI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        U.isOpen_of_isClosed_of_finiteIndex (Λ.map Δ.subtype).isClosed_topologicalClosure

/-- Form of the decomposition used after transfer. -/
theorem inside_of_le [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G))
    (hd : Δ ≤ U) (R : Type) [CommRing R] :
    Nonempty (T R Δ ≃ₗ[R] ((G ⧸ U) × (G ⧸ U) → T R (Δ.subgroupOf U))) :=
  Eq.mp (congrArg (fun D => Nonempty (T R D ≃ₗ[R] ((G ⧸ U) × (G ⧸ U) → T R (Δ.subgroupOf U))))
    (Subgroup.map_subgroupOf_eq_of_le hd)) (inside_formula U hU (Δ.subgroupOf U) R)

end

end CompletedMaps
