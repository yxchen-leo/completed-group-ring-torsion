module

public import BalancedMaps
public import Cosets

/-!
# Algebraic open subgroup formula and decomposition by pairs of cosets
-/

@[expose] public section

namespace CompletedMaps
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]
variable {M N ι : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

@[implicit_reducible] def tensorGroup (R : Type) [CommRing R] {A : Type} [Group A]
    [TopologicalSpace A] (Δ : Subgroup A) : AddCommGroup (T R Δ) := inferInstance

@[implicit_reducible] def tensorMonoid (R : Type) [CommRing R] {A : Type} [Group A]
    [TopologicalSpace A] (Δ : Subgroup A) : AddCommMonoid (T R Δ) := inferInstance

@[implicit_reducible] def tensorModule (R : Type) [CommRing R] {A : Type} [Group A]
    [TopologicalSpace A] (Δ : Subgroup A) : Module R (T R Δ) := inferInstance

attribute [local instance 2000] tensorGroup tensorMonoid tensorModule

def decompose [Fintype ι] (out : ι → M →ₗ[R] N) (put : ι → N →ₗ[R] M)
    (hi : ∀ i z, out i (put i z) = z)
    (ho : ∀ i j, i ≠ j → ∀ z, out i (put j z) = 0)
    (hs : ∀ z, ∑ i, put i (out i z) = z) : M ≃ₗ[R] (ι → N) where
  toLinearMap := LinearMap.pi out
  invFun f := ∑ i, put i (f i)
  left_inv := hs
  right_inv f := funext fun i =>
    (map_sum (out i) (fun j => put j (f j)) Finset.univ).trans
      ((Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (f := fun j => out i (put j (f j))) (fun j _ h => ho i j (Ne.symm h) _)).trans (hi i _))

def tensorDecompose [Fintype ι] (Γ : Subgroup G) (Δ : Subgroup H)
    (out : ι → T R Γ →ₗ[R] T R Δ) (put : ι → T R Δ →ₗ[R] T R Γ)
    (hi : ∀ i a b, out i (put i (pair R Δ a b)) = pair R Δ a b)
    (ho : ∀ i j, i ≠ j → ∀ a b, out i (put j (pair R Δ a b)) = 0)
    (hs : ∀ x y, ∑ i, put i (out i (pair R Γ x y)) = pair R Γ x y) :
    T R Γ ≃ₗ[R] (ι → T R Δ) := by
  refine decompose out put (fun i => tensor_ext Δ ((out i).comp (put i)) LinearMap.id (hi i))
    (fun i j h => tensor_ext Δ ((out i).comp (put j)) 0 (ho i j h)) ?_
  exact fun z => pair_induction Γ (P := fun t => ∑ i, put i (out i t) = t) z hs
    (fun x y hx hy => (Finset.sum_congr rfl (fun i _ => (congrArg (put i) (map_add (out i) x y)).trans
      (map_add (put i) _ _))).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hx hy)))

variable (U : Subgroup G) [IsTopologicalGroup G] [CompactSpace G] (hU : IsOpen (U : Set G))
  (Λ : Subgroup U) (Γ : Subgroup G)

def putBoth (x y : G) : T R Λ →ₗ[R] T R (Λ.map U.subtype) := by
  refine lift Λ ((pair R (Λ.map U.subtype)).compl₁₂ (lput U x) (rput U y)) ?_
  intro u hu a b
  simpa only [LinearMap.compl₁₂_apply, lput_right, rput_left] using
    pair_bal (Λ.map U.subtype) (g := (u : G)) ⟨u, hu, rfl⟩ (lput U x a) (rput U y b)

def getBoth (x y : G) : T R (Λ.map U.subtype) →ₗ[R] T R Λ := by
  refine lift (Λ.map U.subtype) ((pair R Λ).compl₁₂ (lget U hU x) (rget U hU y)) ?_
  rintro _ ⟨u,hu,rfl⟩ a b
  simpa only [LinearMap.compl₁₂_apply, Subgroup.subtype_apply, lget_right, rget_left] using
    pair_bal Λ hu (lget U hU x a) (rget U hU y b)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem putBoth_pair (x y : G) (a b : C R U) :
    putBoth U Λ x y (pair R Λ a b) = pair R (Λ.map U.subtype) (lput U x a) (rput U y b) := rfl

theorem getBoth_pair (x y : G) (a b : C R G) :
    getBoth U hU Λ x y (pair R (Λ.map U.subtype) a b) =
      pair R Λ (lget U hU x a) (rget U hU y b) := rfl

theorem sum_pair [Fintype ι] (Δ : Subgroup H) (a : ι → C R H) (b : C R H) :
    ∑ i, pair R Δ (a i) b = pair R Δ (∑ i, a i) b :=
  (map_sum ((pair R Δ).flip b) a Finset.univ).symm

theorem sum_pair_right [Fintype ι] (Δ : Subgroup H) (a : C R H) (b : ι → C R H) :
    ∑ i, pair R Δ a (b i) = pair R Δ a (∑ i, b i) :=
  (map_sum (pair R Δ a) b Finset.univ).symm

theorem pair_zero_left (Δ : Subgroup H) (a : C R H) : pair R Δ 0 a = 0 :=
  map_zero ((pair R Δ).flip a)

/-- Both factors split if all balancing elements belong to the open subgroup. -/
def inside [Fintype (G ⧸ U)] (s : G ⧸ U → G) (hs : ∀ i, (s i : G ⧸ U) = i) :
    T R (Λ.map U.subtype) ≃ₗ[R] ((G ⧸ U) × (G ⧸ U) → T R Λ) := by
  refine tensorDecompose (Λ.map U.subtype) Λ
    (fun ij => getBoth U hU Λ (s ij.1) (s ij.2))
    (fun ij => putBoth U Λ (s ij.1) (s ij.2)) ?_ ?_ ?_
  · intro i a b
    rw [putBoth_pair, getBoth_pair, lget_put, rget_put]
  · intro i j h a b
    rw [putBoth_pair, getBoth_pair]
    by_cases h₁ : i.1 = j.1
    · have h₂ : (s i.2 : G ⧸ U) ≠ (s j.2 : G ⧸ U) := fun e => h (Prod.ext h₁
        ((hs i.2).symm.trans (e.trans (hs j.2))))
      rw [rget_other U hU h₂, map_zero]
    · have h₂ : (s i.1 : G ⧸ U) ≠ (s j.1 : G ⧸ U) := fun e => h₁
        ((hs i.1).symm.trans (e.trans (hs j.1)))
      rw [lget_other U hU h₂, pair_zero_left]
  · intro x y
    rw [Fintype.sum_prod_type]
    simp only [getBoth_pair, putBoth_pair, sum_pair_right, assemble_right U hU s hs,
      sum_pair, assemble_left U hU s hs]

include hU in
/-- Non-dense formula (6.2), indexed by a pair of cosets. -/
theorem inside_formula (R : Type) [CommRing R] :
    Nonempty (T R (Λ.map U.subtype) ≃ₗ[R] ((G ⧸ U) × (G ⧸ U) → T R Λ)) :=
  letI := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (G ⧸ U)
  ⟨inside U hU Λ Quotient.out QuotientGroup.out_eq'⟩

open Classical in
include hU in
omit [CompactSpace G] in
theorem normalized_reps (hΓ : Dense (Γ : Set G)) :
    ∃ s : G ⧸ U → G, (∀ i, (s i : G ⧸ U) = i) ∧ (∀ i, s i ∈ Γ) ∧
      s ((1 : G) : G ⧸ U) = 1 :=
  (representatives U hU Γ hΓ).elim fun s h =>
    ⟨fun i => if i = ((1 : G) : G ⧸ U) then 1 else s i,
     fun i => dite (i = ((1 : G) : G ⧸ U))
       (fun e => (congrArg (QuotientGroup.mk (s := U)) (ite_eq_left e)).trans e.symm)
       (fun e => (congrArg (QuotientGroup.mk (s := U)) (ite_eq_right e)).trans (h.1 i)),
     fun i => iteInduction (fun _ => Γ.one_mem) (fun _ => h.2 i), ite_eq_left rfl⟩

def openPut (x : G) : T R (Γ.comap U.subtype) →ₗ[R] T R Γ :=
  lift _ ((pair R Γ).compl₁₂ (inc R U).toLinearMap (rput U x)) fun u hu a b =>
    (congrArg ((pair R Γ).flip (rput U x b))
      ((map_mul (inc R U) a _).trans (congrArg (inc R U a * ·) (inc_element U u)))).trans
    ((pair_bal Γ (g := (u : G)) hu _ _).trans
      (congrArg (pair R Γ (inc R U a)) (rput_left U x u b).symm))

omit [CompactSpace G] [IsTopologicalGroup G] in
theorem openPut_pair (x : G) (a b : C R U) :
    openPut U Γ x (pair R (Γ.comap U.subtype) a b) =
      pair R Γ (inc R U a) (rput U x b) := rfl

variable [Fintype (G ⧸ U)] (s : G ⧸ U → G)
  (hs : ∀ i, (s i : G ⧸ U) = i) (hΓ : ∀ i, s i ∈ Γ)

def openSum (x : G) : C R G →ₗ[R] C R G →ₗ[R] T R (Γ.comap U.subtype) :=
  ∑ j, (pair R (Γ.comap U.subtype)).compl₁₂ (rget U hU (s j))
    ((rget U hU x).comp (LinearMap.mulLeft R (groupElement R (s j)⁻¹)))

theorem openSum_apply (x : G) (a b : C R G) :
    openSum U hU Γ s x a b = ∑ j, pair R (Γ.comap U.subtype) (rget U hU (s j) a)
      (rget U hU x (groupElement R (s j)⁻¹ * b)) := by
  simp only [openSum, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]

include hs hΓ in
theorem openSum_bal (x : G) : Balanced Γ (openSum (R := R) U hU Γ s x) :=
  fun γ hγ a b => (openSum_apply U hU Γ s x _ _).trans
    ((Fintype.sum_equiv (MulAction.toPerm γ) _ (fun j =>
      pair R (Γ.comap U.subtype) (rget U hU (s j) a)
        (rget U hU x (groupElement R (s j)⁻¹ * (groupElement R γ * b))))
      (fun j => (change_rep U hs hΓ hγ j).elim fun u h =>
        (congrArg ((pair R (Γ.comap U.subtype)).flip _) (rget_move U hU h.2 a)).trans
        ((pair_bal (Γ.comap U.subtype) (g := u) h.1 _ _).trans
          (congrArg (pair R (Γ.comap U.subtype) _)
            ((rget_left U hU x u _).symm.trans
              (congrArg (rget U hU x) (translate_move U h.2 b).symm)))))).trans
       (openSum_apply U hU Γ s x _ _).symm)

def openGet (x : G) : T R Γ →ₗ[R] T R (Γ.comap U.subtype) :=
  lift Γ (openSum U hU Γ s x) (openSum_bal U hU Γ s hs hΓ x)

theorem openGet_pair (x : G) (a b : C R G) :
    openGet U hU Γ s hs hΓ x (pair R Γ a b) =
      ∑ j, pair R (Γ.comap U.subtype) (rget U hU (s j) a)
        (rget U hU x (groupElement R (s j)⁻¹ * b)) :=
  openSum_apply U hU Γ s x a b

omit [Fintype (G ⧸ U)] [CompactSpace G] [IsTopologicalGroup G] in
theorem inc_one (a : C R U) : rput U 1 a = inc R U a := by
  rw [rput_apply, inv_one, element_one, mul_one]

variable (h1 : s ((1 : G) : G ⧸ U) = 1)

include h1 in
theorem openGet_first (x : G) (a : C R U) (b : C R G) :
    openGet U hU Γ s hs hΓ x (pair R Γ (inc R U a) b) =
      pair R (Γ.comap U.subtype) a (rget U hU x b) := by
  rw [openGet_pair, ← inc_one U a, Finset.sum_eq_single_of_mem ((1 : G) : G ⧸ U)
    (Finset.mem_univ _) (fun j _ hj =>
      (congrArg (fun v => pair R (Γ.comap U.subtype) v (rget U hU x (groupElement R (s j)⁻¹ * b)))
        (rget_other U hU (x := s j) (y := 1) (fun e => hj ((hs j).symm.trans e)) a)).trans
          (pair_zero_left _ _))]
  rw [h1, rget_put, inv_one, element_one, one_mul]

include hs hΓ in
theorem open_rebuild_one (j : G ⧸ U) (a b : C R G) :
    ∑ i, openPut U Γ (s i) (pair R (Γ.comap U.subtype) (rget U hU (s j) a)
      (rget U hU (s i) (groupElement R (s j)⁻¹ * b))) =
        pair R Γ (rput U (s j) (rget U hU (s j) a)) b :=
  (sum_pair_right Γ (inc R U (rget U hU (s j) a))
    (fun i => rput U (s i) (rget U hU (s i) (groupElement R (s j)⁻¹ * b)))).trans
      ((congrArg (pair R Γ _) (assemble_right U hU s hs _)).trans
        (pair_bal Γ (Γ.inv_mem (hΓ j)) _ b).symm)

theorem open_rebuild (a b : C R G) :
    ∑ i, openPut U Γ (s i) (openGet U hU Γ s hs hΓ (s i) (pair R Γ a b)) =
      pair R Γ a b := by
  simp only [openGet_pair, map_sum]
  rw [Finset.sum_comm]
  simp only [open_rebuild_one U hU Γ s hs hΓ, sum_pair, assemble_right U hU s hs]

def openDecompose : T R Γ ≃ₗ[R] ((G ⧸ U) → T R (Γ.comap U.subtype)) :=
  tensorDecompose Γ (Γ.comap U.subtype) (fun i => openGet U hU Γ s hs hΓ (s i))
    (fun i => openPut U Γ (s i))
    (fun i a b => (openGet_first U hU Γ s hs hΓ h1 (s i) a (rput U (s i) b)).trans
      (congrArg (pair R (Γ.comap U.subtype) a) (rget_put U hU (s i) b)))
    (fun i j h a b => (openGet_first U hU Γ s hs hΓ h1 (s i) a (rput U (s j) b)).trans
      ((congrArg (pair R (Γ.comap U.subtype) a)
        (rget_other U hU (x := s i) (y := s j) (fun e => h ((hs i).symm.trans (e.trans (hs j)))) b)).trans
          (map_zero _)))
    (open_rebuild U hU Γ s hs hΓ)

include hU in
omit [Fintype (G ⧸ U)] in
/-- Lemma 5.2. For an open subgroup the multiplicity is the index, even for
nonabelian ambient groups. The index set is finite by compactness. -/
theorem open_formula (R : Type) [CommRing R] (hd : Dense (Γ : Set G)) :
    Nonempty (T R Γ ≃ₗ[R] ((G ⧸ U) → T R (Γ.comap U.subtype))) :=
  letI := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (G ⧸ U)
  (normalized_reps U hU Γ hd).elim fun s' h =>
    ⟨openDecompose U hU Γ s' h.1 h.2.1 h.2.2⟩

end

end CompletedMaps
