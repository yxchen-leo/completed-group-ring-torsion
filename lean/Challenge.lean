module
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
/-!
# Prime-power torsion in an algebraic tensor of completed group rings
Andrei Jaikin asked on MathOverflow (question 300445) whether the tensor is
always torsion-free as an abelian group. We negate the universal assertion,
compare the two presentations of the tensor, and give a free abelian rank-six
family for every prime p and positive exponent e. Further statements record
the precise inputs for the geometric and group-theoretic deductions. The statement of Target adapts the formalization by @romechenko
in Open Math Agents. See the README and formalization.yaml for exact sources.
-/
@[expose] public section
open scoped TensorProduct
namespace OMA.S_mo_300445
variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
/-- The ordinary group algebra at an open normal subgroup U.
For compact G the quotient group is finite. -/
abbrev Stage (U : OpenNormalSubgroup G) :=
  MonoidAlgebra R (G ⧸ U.toSubgroup)
/-- For U ≤ V, the algebra map induced by the projection from G/U to G/V. -/
noncomputable def transition {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    Stage R U →ₐ[R] Stage R V :=
  MonoidAlgebra.mapDomainAlgHom R R
    (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) (fun _ hx => h hx))
/-- The compatible families in the product of all stages, with coordinatewise
operations. For compact profinite G this is the completed group algebra. -/
noncomputable def Completed (G : Type) [Group G] [TopologicalSpace G] :
    Subalgebra R (∀ U : OpenNormalSubgroup G, Stage R U) where
  carrier := {x | ∀ (U V : OpenNormalSubgroup G) (h : U ≤ V), transition R h (x U) = x V}
  zero_mem' := by
    intro U V h
    exact map_zero (transition R h)
  one_mem' := by
    intro U V h
    exact map_one (transition R h)
  add_mem' := by
    intro a b ha hb U V h
    change transition R h (a U + b U) = a V + b V
    rw [map_add, ha U V h, hb U V h]
  mul_mem' := by
    intro a b ha hb U V h
    change transition R h (a U * b U) = a V * b V
    rw [map_mul, ha U V h, hb U V h]
  algebraMap_mem' := by
    intro r U V h
    exact (transition R h).commutes r
/-- The family of basis elements at the images of g in all the quotients. -/
noncomputable def groupElement (g : G) : Completed R G :=
  ⟨fun U => MonoidAlgebra.of R (G ⧸ U.toSubgroup) (QuotientGroup.mk' U.toSubgroup g), by
    intro U V h
    simp [transition]; rfl⟩
/-- The algebraic span of the differences between right multiplication in
the first tensor factor and left multiplication in the second by a member
of Γ. No topological closure is taken. -/
noncomputable def balancedRelations (Γ : Subgroup G) :
    Submodule R (Completed R G ⊗[R] Completed R G) :=
  Submodule.span R {t | ∃ (a b : Completed R G) (γ : Γ),
    t = ((a * groupElement R (γ : G)) ⊗ₜ[R] b) -
        (a ⊗ₜ[R] (groupElement R (γ : G) * b))}
/-- The universal torsion-freeness assertion. The group is a compact Hausdorff
totally disconnected topological group whose open normal quotients are p-groups.
The subgroup is abstractly finitely generated and dense. For every positive
integer n, if n times a representative belongs to the relation span then so
does the representative itself. The coefficient ring is the p-adic integers. -/
def Target : Prop :=
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
      ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
        ∀ (n : ℕ) (x : Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G),
          0 < n → n • x ∈ balancedRelations (PadicInt p) Γ →
            x ∈ balancedRelations (PadicInt p) Γ
end OMA.S_mo_300445
open OMA.S_mo_300445
namespace TensorBalance
variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
/-- The group element of the completed group algebra at all quotient stages. -/
noncomputable def elementHom : G →* Completed R G where
  toFun := groupElement R
  map_one' := Subtype.ext (funext fun U =>
    (map_one ((MonoidAlgebra.of R _).comp (QuotientGroup.mk' U.toSubgroup))))
  map_mul' g h := Subtype.ext (funext fun U =>
    (map_mul ((MonoidAlgebra.of R _).comp (QuotientGroup.mk' U.toSubgroup)) g h))
/-- Extend the inclusion of the subgroup linearly to its ordinary group ring. -/
noncomputable def incl : MonoidAlgebra R Γ →ₐ[R] Completed R G :=
  MonoidAlgebra.lift R _ Γ ((elementHom R).comp Γ.subtype)
/-- Relations obtained by balancing by every element of the ordinary group ring. -/
noncomputable def ringRelations :
    Submodule R (Completed R G ⊗[R] Completed R G) :=
  Submodule.span R {t | ∃ (a b : Completed R G) (u : MonoidAlgebra R Γ),
    t = ((a * incl R Γ u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (incl R Γ u * b))}
variable {H : Type} [CommGroup H] [TopologicalSpace H] (Δ : Subgroup H)
/-- The algebra on the completed ring induced by the ordinary subgroup ring. -/
@[instance_reducible] noncomputable def groupRingAlgebra :
    Algebra (MonoidAlgebra R Δ) (Completed R H) :=
  (incl R Δ).toRingHom.toAlgebra
attribute [local instance] groupRingAlgebra
/-- Scalar multiplication by R agrees with restriction along the ring maps. -/
local instance ringTower : IsScalarTower R (MonoidAlgebra R Δ) (Completed R H) :=
  IsScalarTower.of_algebraMap_eq fun r => ((incl R Δ).commutes r).symm
end TensorBalance
namespace TensorBalance
section General
variable (R A S : Type) [CommRing R] [Ring A] [Ring S] [Algebra R A] [Algebra R S]
  (ι : A →ₐ[R] S)
/-- The relations for right multiplication in the first copy and left
multiplication in the second, with no commutativity assumption on A or S. -/
noncomputable def relations : Submodule R (S ⊗[R] S) :=
  Submodule.span R {z | ∃ (a b : S) (u : A),
    z = ((a * ι u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (ι u * b))}
/-- The tensor has the defining property over A. The elementary pair
is additive in each argument and balanced for each u in A. -/
def IsTensorPresentation : Prop :=
  let N := relations R A S ι
  let q := fun (a b : S) => N.mkQ (a ⊗ₜ[R] b)
  (∀ a a' b, q (a+a') b = q a b + q a' b) ∧
  (∀ a b b', q a (b+b') = q a b + q a b') ∧
  (∀ a b u, q (a * ι u) b = q a (ι u * b)) ∧
  ∀ (B : Type) [AddCommGroup B] (f : S →+ S →+ B),
    (∀ a b u, f (a * ι u) b = f a (ι u * b)) →
      ∃! F : ((S ⊗[R] S) ⧸ N) →+ B, ∀ a b : S, F (q a b) = f a b
end General
/-- Canonical quotient, keeping the scalar ring and module explicit. -/
abbrev Factor {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    (N : Submodule K M) := M ⧸ N
variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
abbrev RingTensor := Factor (K := R) (M := Completed R G ⊗[R] Completed R G)
  (ringRelations R Γ)
/-- The quotient for the ordinary subgroup ring satisfies the universal
property of an algebraic tensor product, also for noncommutative groups. -/
theorem ring_presentation :
    IsTensorPresentation R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) := by
  sorry
/-- The relation space in the universal property is the one used in the
torsion test. -/
theorem relation_space :
    relations R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) =
      balancedRelations R Γ := by
  sorry
/-- Over the p-adic integers it suffices to test multiplication by p. -/
theorem prime_test (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (PadicInt p) M] :
    IsAddTorsionFree M ↔ Function.Injective (fun x : M => p • x) := by
  sorry
end TensorBalance
namespace GroupRingTorsionClaim
/-- A negative answer to Andrei Jaikin's universal question on MathOverflow. -/
theorem counterexample : ¬ OMA.S_mo_300445.Target := by
  sorry
/-- The additive 2-adic plane, written multiplicatively to form its group algebra. -/
abbrev Plane := Multiplicative (PadicInt 2 × PadicInt 2)
/-- The completed group ring of the plane with 2-adic coefficients. -/
abbrev Series := ↥(Completed (PadicInt 2) Plane)
/-- For arbitrary groups, balancing by group elements gives exactly the
relations generated by balancing by all finite group-ring combinations. -/
theorem balance_span (R : Type) [CommRing R] {G : Type} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    balancedRelations R Γ = TensorBalance.ringRelations R Γ := by
  sorry
/-- The additive quotient of a module by the indicated relation submodule. -/
abbrev Modulo {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) := M ⧸ N
/-- For each group and subgroup separately, the saturation test in Target
is equivalent to additive torsion-freeness of the quotient balancing by every
element of the ordinary subgroup ring. Neither group needs to be abelian. -/
theorem torsion_criterion (R : Type) [CommRing R] {G : Type} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    (∀ (n : ℕ) (x : Completed R G ⊗[R] Completed R G),
      0 < n → n • x ∈ balancedRelations R Γ → x ∈ balancedRelations R Γ) ↔
    IsAddTorsionFree (Modulo (R := R) (M := Completed R G ⊗[R] Completed R G)
      (TensorBalance.ringRelations R Γ)) := by
  sorry
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
/-- For an abelian group, the algebraic tensor over its subgroup ring is the
quotient by precisely these relations. The comparison sends each pure tensor
to the pure tensor formed by the same two elements. -/
theorem comparison (R : Type) [CommRing R] {H : Type} [CommGroup H]
    [TopologicalSpace H] (Δ : Subgroup H) :
    ∃ π : (Completed R H ⊗[R] Completed R H) →ₗ[R]
          (Completed R H ⊗[MonoidAlgebra R Δ] Completed R H),
      (∀ a b : Completed R H, π (a ⊗ₜ[R] b) = a ⊗ₜ[MonoidAlgebra R Δ] b) ∧
      Function.Surjective π ∧ π.ker = balancedRelations R Δ := by
  sorry
/-- A dense free abelian subgroup of rank six with a binary grid of order-two
classes. Every nonempty finite subsum remains nonzero modulo twice the tensor. -/
theorem binary_family :
    ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ z : ℕ × ℕ → (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series),
        (∀ i, (2 : ℕ) • z i = 0) ∧
        ∀ s : Finset (ℕ × ℕ), s.Nonempty → ∀ w, ∑ t ∈ s, z t ≠ (2 : ℕ) • w := by
  sorry
/-- The case p = 2 and e = 1 of the direct-sum construction. The image of
every nonzero vector is still nonzero after reduction modulo two. -/
theorem direct_sum :
    ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ ZMod 2) →+ (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ (2 : ℕ) • w := by
  sorry
/-- Jaikin's question in the quotient presentation of the algebraic tensor. -/
def Original : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
    ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
      IsAddTorsionFree (TensorBalance.RingTensor (PadicInt p) Γ)
/-- The positive statements agree for all groups, including nonabelian groups. -/
theorem catalogue_iff_original : Target ↔ Original := by
  sorry
/-- Carry the disproof through the two presentations. -/
theorem original_false : ¬ Original := by
  sorry
/-- A direct counterexample in Mathlib's tensor over the commutative subgroup
ring. The group is the pro-2 plane and the subgroup is free of rank six. -/
theorem actual_torsion :
    ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ¬ IsAddTorsionFree (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series) := by
  sorry
set_option synthInstance.maxSize 768 in
set_option synthInstance.maxHeartbeats 90000 in
/-- Theorem 1.1 with independence even after taking the quotient modulo p^e. -/
theorem arbitrary_order (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) :
    let G := Multiplicative (PadicInt p × PadicInt p)
    IsMulTorsionFree G ∧
    (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
    ∃ Γ : Subgroup G, Group.FG Γ ∧ Dense (Γ : Set G) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ f : (ℕ →₀ ZMod (p^e)) →+
          (Completed (PadicInt p) G ⊗[MonoidAlgebra (PadicInt p) Γ] Completed (PadicInt p) G),
        Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w, f u ≠ (p^e) • w := by
  sorry
/-- Lemma 2.1 over any countable commutative base. -/
theorem countable_avoidance (R A ι : Type) [CommRing R] [Countable R]
    [CommRing A] [Algebra R A] [IsNoetherianRing A]
    (f : ι → A) (hf : ∀ i j, i ≠ j → IsUnit (f i - f j)) :
    {i | ¬ IsRegular (f i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] f i)}.Countable := by
  sorry
/-- Name this projected instance explicitly so the two independent modules
export the same class argument in the balanced quotient. -/
local instance (priority := 2000) subalgebraAdd (R A : Type) [CommRing R] [Ring A]
    [Algebra R A] : AddSubmonoidClass (Subalgebra R A) A :=
  Subalgebra.instSubsemiringClass.toAddSubmonoidClass
/-- The algebraic presentation, with no completion on the tensor. -/
abbrev BalancedTensor (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) := Modulo (R := R) (M := Completed R G ⊗[R] Completed R G) (balancedRelations R Γ)
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000
/-- Section 5.2. The product has the first tensor as a direct summand. -/
theorem product_summand (R : Type) [CommRing R] {G H : Type}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (Γ : Subgroup G) (Δ : Subgroup H) :
    ∃ (i : BalancedTensor R Γ →ₗ[R] BalancedTensor R (Γ.prod Δ))
      (π : BalancedTensor R (Γ.prod Δ) →ₗ[R] BalancedTensor R Γ), Function.LeftInverse π i := by
  sorry
/-- Lemma 5.2. No normality assumption on the open subgroup. -/
theorem open_formula (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Γ U : Subgroup G)
    (hd : Dense (Γ : Set G)) (ho : IsOpen (U : Set G)) :
    Nonempty (BalancedTensor R Γ ≃ₗ[R] ((G ⧸ U) → BalancedTensor R (Γ.comap U.subtype))) := by
  sorry
/-- Both coset indices occur when the balancing subgroup lies inside U. -/
theorem inside_formula (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G) (ho : IsOpen (U : Set G))
    (Λ : Subgroup U) :
    Nonempty (BalancedTensor R (Λ.map U.subtype) ≃ₗ[R] ((G ⧸ U) × (G ⧸ U) → BalancedTensor R Λ)) := by
  sorry
/-- Finite case of Proposition 5.3. -/
theorem finite_torsion_free (R : Type) [CommRing R] [IsAddTorsionFree R]
    {G : Type} [Group G] [TopologicalSpace G] [Finite G] [T1Space G]
    (Γ : Subgroup G) (hd : Dense (Γ : Set G)) : IsAddTorsionFree (BalancedTensor R Γ) := by
  sorry
/-- Uniform loss bound and preservation of the countable direct sum. -/
theorem survive_subgroup (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Δ : Subgroup G) (Λ : Subgroup Δ)
    [Λ.FiniteIndex] (hd : Dense (Δ : Set G)) (p : ℕ) [Fact p.Prime] (a C : ℕ)
    (ha : 0 < a) (hl : Λ.index ∣ p^C)
    (h : ∃ f : (ℕ →₀ ZMod (p^(a+C))) →+ BalancedTensor R Δ, Function.Injective f) :
    ∃ f : (ℕ →₀ ZMod (p^a)) →+
        BalancedTensor R ((Λ.map Δ.subtype).subgroupOf (Λ.map Δ.subtype).topologicalClosure),
      Function.Injective f := by
  sorry
/-- The integral completed group algebra of the plane, including the characters
on both axes and coefficientwise continuity. -/
theorem plane_power_series (p : ℕ) [Fact p.Prime] :
    let G := Multiplicative (PadicInt p × PadicInt p)
    ∃ F : Completed (PadicInt p) G ≃ₐ[PadicInt p] MvPowerSeries Bool (PadicInt p),
      F (groupElement (PadicInt p) (Multiplicative.ofAdd ((1 : PadicInt p),(0 : PadicInt p)))) =
        1 + MvPowerSeries.X false ∧
      F (groupElement (PadicInt p) (Multiplicative.ofAdd ((0 : PadicInt p),(1 : PadicInt p)))) =
        1 + MvPowerSeries.X true ∧
      ∀ d, Continuous (fun g : G => MvPowerSeries.coeff d (F (groupElement (PadicInt p) g))) := by
  sorry
/-- Includes both coefficient rings and finite sets of variables. -/
theorem flat_series (B σ : Type) [CommRing B] [Finite σ] [IsNoetherianRing B] :
    Module.Flat (MvPolynomial σ B) (MvPowerSeries σ B) := by
  sorry
theorem flat_polynomial_tensor (B σ : Type) [CommRing B] [Finite σ] [IsNoetherianRing B] :
    Module.Flat (MvPowerSeries σ B) (MvPowerSeries σ B ⊗[MvPolynomial σ B] MvPowerSeries σ B) := by
  sorry
theorem polynomial_tensor_torsion_free (B σ : Type) [CommRing B] [Finite σ]
    [IsNoetherianRing B] [IsAddTorsionFree B] :
    IsAddTorsionFree (MvPowerSeries σ B ⊗[MvPolynomial σ B] MvPowerSeries σ B) := by
  sorry
/-- Theorem 6.1. The ambient group, including its topology, precedes the
quantifier on the exponent. The tensors use only the algebraic relations. -/
theorem fixed_two (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
      IsMulTorsionFree G ∧
      (∃ K : Subgroup G, IsOpen (K : Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧
      ∀ a : ℕ, 0 < a → ∃ Γ : Subgroup G, (∃ x y : G, Γ = Subgroup.closure {x,y}) ∧
        Dense (Γ : Set G) ∧ ∃ f : (ℕ →₀ ZMod (p^a)) →+ BalancedTensor (PadicInt p) Γ, Function.Injective f := by
  sorry
theorem generator_coordinates {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime]
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (g : G) (hd : Dense (Subgroup.zpowers g : Set G)) (hg : ¬ IsOfFinOrder g) :
    ∃ f : G ≃* Multiplicative (PadicInt p), Continuous f ∧ Continuous f.symm ∧
      f g = Multiplicative.ofAdd 1 := by
  sorry

theorem one_generator {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime]
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (g : G) (hd : Dense (Subgroup.zpowers g : Set G)) :
    IsAddTorsionFree (BalancedTensor (PadicInt p) (Subgroup.zpowers g)) := by
  sorry

theorem minimum_two (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
      IsMulTorsionFree G ∧
      (∃ K : Subgroup G, IsOpen (K : Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧
      ∀ a : ℕ, 0 < a → ∃ Γ : Subgroup G, (∃ x y : G, Γ = Subgroup.closure {x,y}) ∧
        (∀ g : G, Γ ≠ Subgroup.zpowers g) ∧ Dense (Γ : Set G) ∧
        ∃ f : (ℕ →₀ ZMod (p^a)) →+ BalancedTensor (PadicInt p) Γ, Function.Injective f := by
  sorry

end GroupRingTorsionClaim
namespace IntegralGrid
variable {E : Type} [CommRing E]
/-- The remainder after the constant and linear terms is a multiple of z squared.
No cancellation or division in E is needed. -/
theorem binomial_remainder (m : ℕ) (z : E) :
    ∃ g : E, (1 + z) ^ m - 1 = (m : E) * z + z ^ 2 * g := by
  sorry
/-- The identities for one entry of the integral grid before imposing
the last two relations. Here q and v stand for x^j and y^k. -/
theorem entry_identities (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    let H₁ := m * (q * B₁) + (q * B₁) ^ 2 * g₁
    let H₂ := m * (q * B₂) + (q * B₂) ^ 2 * g₂
    q * T = H₁ * C₂ - H₂ * C₁ ∧
    v * T = H₁ * B₂ - H₂ * B₁ ∧
    T = v * C₁ * C₂ * (B₁ * g₁ - B₂ * g₂) := by
  sorry
/-- Annihilation in the balanced quotient. In particular the last
identity is integral and does not use cancellation of m. -/
theorem annihilation (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂)
    (h₃ : m * (q * B₁) + (q * B₁) ^ 2 * g₁ = 0)
    (h₄ : m * (q * B₂) + (q * B₂) ^ 2 * g₂ = 0) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    q * T = 0 ∧ v * T = 0 ∧ m * T = 0 := by
  sorry
/-- The rectangular shifts reduce independence at every order m to the
order of a single corner modulo m. Indices in Lean start at zero. -/
theorem direct_sum (m : ℕ) (hm : 1 < m) (x y : E) (z : ℕ × ℕ → E)
    (h₀ : ∀ t, m • z t = 0)
    (hx : ∀ i j, x ^ (i+1) * z (i,j) = 0)
    (hy : ∀ i j, y ^ (j+1) * z (i,j) = 0)
    (ht : ∀ i j, x ^ i * y ^ j * z (i,j) = z (0,0))
    (hc : ∀ c : ℕ, 0 < c → c < m → ∀ w, c • z (0,0) ≠ m • w) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ E,
      (∀ t, f (Finsupp.single t 1) = z t) ∧ Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w : E, f u ≠ m • w := by
  sorry
end IntegralGrid
namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
theorem lift_independent {S M E : Type} [AddCommGroup S] [AddCommGroup M] [CommRing E]
    (m : ℕ) (hm : 1 < m) (π : S →+ M) (hπ : Function.Surjective π)
    (P : S →+ E) (hp : ∀ {t}, π t = 0 → P t = 0) (hm₀ : (m:E) = 0)
    (x y : E) (z : ℕ × ℕ → S)
    (h₀ : ∀ t, m • π (z t) = 0)
    (hx : ∀ i j, x ^ (i+1) * P (z (i,j)) = 0)
    (hy : ∀ i j, y ^ (j+1) * P (z (i,j)) = 0)
    (hc : ∀ i j (c : ℕ), 0 < c → c < m → c • (x ^ i * y ^ j * P (z (i,j))) ≠ 0) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ M,
      (∀ t, f (Finsupp.single t 1) = π (z t)) ∧ Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w : M, f u ≠ m • w := by
  sorry
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
def Avoid (c a : Dq) : Prop :=
  ∀ i j k : ℤ, (i : Dq) + j * c + k * a = 0 → k = 0
noncomputable def hor (a : Dq) : Gq := Multiplicative.ofAdd (a,0)
noncomputable def ver (a : Dq) : Gq := Multiplicative.ofAdd (0,a)
noncomputable def ge : Gq →* Sq where
  toFun := groupElement Dq
  map_one' := by
    apply Subtype.ext
    funext U
    change (MonoidAlgebra.of _ _) (QuotientGroup.mk' U.toSubgroup 1) = 1
    rw [map_one,map_one]
  map_mul' a b := by
    apply Subtype.ext
    funext U
    change (MonoidAlgebra.of _ _) (QuotientGroup.mk' U.toSubgroup (a*b)) = _
    rw [map_mul,map_mul]
    rfl
noncomputable def cutJet {S : Type} [CommRing S] [Algebra Dq S]
    (x : S) (n : ℕ) (c : ℕ → Dq) : S :=
  ∑ i ∈ Finset.range n, c i • x^i
def JetAxis {S : Type} [CommRing S] [Algebra Dq S] (f : Dq → S) : Prop :=
  ∀ (a : Dq) (n : ℕ), ∃ (c : ℕ → Dq) (u : S), f a-cutJet (f 1-1) n c = (f 1-1)^n*u
theorem pro_prime (U : OpenNormalSubgroup Gq) : IsPGroup p (Gq ⧸ U.toSubgroup) := by
  sorry
theorem jets_hor : JetAxis (fun a : Dq => ge (hor a)) := by
  sorry
theorem jets_ver : JetAxis (fun a : Dq => ge (ver a)) := by
  sorry
variable (m : ℕ)
noncomputable def six (a b c d : Dq) : Set Gq :=
  {hor 1,ver 1,hor (a*(m : Dq)),hor (c*(m : Dq)),hor a * ver (-b),hor c * ver (-d)}
noncomputable def gamma (a b c d : Dq) : Subgroup Gq :=
  Subgroup.closure (six m a b c d)
abbrev Zsix := Multiplicative (Fin 6 → ℤ)
theorem gamma_fg (a b c d : Dq) : Group.FG (gamma m a b c d) := by
  sorry
theorem gamma_dense (a b c d : Dq) : Dense (gamma m a b c d : Set Gq) := by
  sorry
theorem gamma_rank (hm : m ≠ 0) {a b c d : Dq} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Nonempty (Zsix ≃* gamma m a b c d) := by
  sorry
end PrimeGrid
namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
abbrev Series (K : Type) [CommRing K] := MvPowerSeries Bool K
noncomputable def vr {K : Type} [CommRing K] (b : Bool) : Series K := MvPowerSeries.X b
variable {p e : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
local notation "Dq" => PadicInt p
local notation "Aq" => Series (ZMod (p ^ e))
structure Powers (f : Dq → A) : Prop where
  zero : f 0 = 1
  add : ∀ a b, f (a+b) = f a * f b
theorem series_sep (v : Bool) (f : Dq → Aq) (h : Powers f)
    (he : f 1 = 1 + vr v) (hd : ∀ a, vr v ∣ f a - 1) :
    ∀ a b : Dq, a ≠ b → ∃ n : ℕ, f a - f b ∣ vr v ^ n := by
  sorry
end PrimeGrid
namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
variable (p e : ℕ) [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
local notation "ordq" => (p ^ e : ℕ)
local notation "Kq" => ZMod (p ^ e)
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
set_option synthInstance.maxSize 512
theorem uniform :
    ∃ a b c d : Dq, ∀ e' : ℕ, 0 < e' →
    let Γ := gamma (p ^ e') a b c d
    ∃ (_ : Group.FG Γ), Dense (Γ : Set Gq) ∧
      Nonempty (Zsix ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ ZMod (p ^ e')) →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ (p ^ e' : ℕ) • w := by
  sorry
theorem family (he : 0 < e) :
    ∃ (Γ : Subgroup Gq) (_ : Group.FG Γ), Dense (Γ : Set Gq) ∧
      Nonempty (Zsix ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ Kq) →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ ordq • w := by
  sorry
end PrimeGrid
namespace FiniteRelations
open TensorProduct
variable {R M N W : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]
/-- A partial test only needs to respect additions and scalar multiplications
whose inputs and outputs have all been named. -/
def Respects (r : Finset R) (s : Finset N) (u : N → W) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s → u (x+y) = u x + u y) ∧
  (∀ c ∈ r, ∀ x ∈ s, c • x ∈ s → u (c • x) = c • u x)
variable (W)
theorem finite_witness {n k : ℕ} (a : Fin n → M) (b : Fin n → N)
    (c : Fin k → M) (d : Fin k → N)
    (h : (∑ i, a i ⊗ₜ[R] b i) = ∑ i, c i ⊗ₜ[R] d i) :
    ∃ (r : Finset R) (s : Finset N), ∀ u : N → W, Respects r s u →
      (∑ i, a i ⊗ₜ[R] u (b i)) = ∑ i, c i ⊗ₜ[R] u (d i) := by
  sorry
variable {A ι : Type} [CommRing A] [Algebra R A]
variable (R)
theorem countable_bad [Countable R] [IsNoetherianRing A] (f : ι → A)
    (hf : ∀ i j, i ≠ j → IsUnit (f i - f j)) :
    {i | ∃ z : A ⊗[R] A, z ≠ 0 ∧ (f i ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] f i) * z = 0}.Countable := by
  sorry
end FiniteRelations
namespace PlaneSupport
open AddCommGroup Module
variable {ι F C M N : Type} [AddCommGroup F] [AddCommGroup C]
  [AddCommGroup M] [AddCommGroup N]
theorem direct_torsion :
    Nonempty ((ι →₀ torsion C) ≃+ torsion (ι →₀ C)) := by
  sorry
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
omit hp in
theorem lift_cycles (d : F →+ M) (π : M →+ N) (hπ : Function.Surjective π)
    (hex : ∀ x, π x = 0 ↔ ∃ y, d y = x)
    (hreg : Function.Injective (fun x : M => p • x))
    (hlift : ∀ y, (∃ x, d y = p • x) → ∃ z t, d z = 0 ∧ y = z + p • t) :
    Function.Injective (fun x : N => p • x) := by
  sorry
theorem no_torsion [Module (PadicInt p) N] (h : Function.Injective (fun x : N => p • x))
    (x : N) (hx : x ∈ torsion N) : x = 0 := by
  sorry
variable {V : Type} [AddCommGroup V] [Module (PadicInt p) V] [Module.Finite (PadicInt p) V]
theorem separated (x : V) (h : ∀ a : ℕ, 0 < a → ∃ y, x = (p^a : ℕ) • y) :
    x = 0 := by
  sorry
theorem recover [Module (PadicInt p) N] (B : Submodule D V)
    (ψ : (ι →₀ V) →+ M) (ρ : M →+ N)
    (hB : ∀ x, (∀ i, x i ∈ B) → ψ x = 0)
    (hred : ∀ x, ψ x = 0 → ∀ i, ∀ a : ℕ, 0 < a →
       ∃ y, x i - (p^a : ℕ) • y ∈ B)
    (hex : ∀ z, ρ z = 0 → ∃ y, ψ y = z)
    (hreg : Function.Injective (fun z : N => p • z)) :
    Nonempty ((ι →₀ torsion (V ⧸ B)) ≃+ torsion M) := by
  sorry
end PlaneSupport
namespace PlaneLines
open Module
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
variable {V ι : Type} [AddCommGroup V] [Module (PadicInt p) V]
  [Module.Free (PadicInt p) V] [Module.Finite (PadicInt p) V]
noncomputable def line (W : Submodule D V) : Submodule D (⋀[D]^2 V) :=
  LinearMap.range (exteriorPower.map 2 W.subtype)
noncomputable def boundaries (W : ι → Submodule D V) : Submodule D (⋀[D]^2 V) :=
  ⨆ i, line (W i)
theorem small (W : Submodule D V) (h : finrank D W ≤ 1) : line W = ⊥ := by
  sorry
omit [Module.Finite (PadicInt p) V] in
theorem line_saturated (W : Submodule D V) (r : V →ₗ[D] W)
    (hr : r.comp W.subtype = LinearMap.id) (x : ⋀[D]^2 V)
    (h : p • x ∈ line W) : x ∈ line W := by
  sorry
variable {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module.Finite ℚ Q]
theorem rank_five_quotient (U : ι → Submodule ℚ Q) (W : ι → Submodule D V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hW : ∀ i, finrank D (W i) ≤ finrank ℚ (U i) - 1)
    (hs : ∀ i, ∃ r : V →ₗ[D] W i, r.comp (W i).subtype = LinearMap.id)
    (hQ : finrank ℚ Q ≤ 5) :
    ∀ z ∈ AddCommGroup.torsion ((⋀[D]^2 V) ⧸ boundaries W), z = 0 := by
  sorry
end PlaneLines
namespace PlaneLines
open Module AddCommGroup
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
variable {V ι F E M N : Type} [AddCommGroup V] [Module (PadicInt p) V]
  [Module.Free (PadicInt p) V] [Module.Finite (PadicInt p) V]
  [AddCommGroup F] [AddCommGroup E] [AddCommGroup M] [AddCommGroup N] [Module (PadicInt p) N]
local notation "L" => (⋀[D]^2 V)
/-- Input data for the comparison with the two-open complex. The two
boundary conditions concern integral relations and finite reductions
respectively. The target M need not be separated. -/
structure Data (W : ι → Submodule D V) (F E M N : Type)
    [AddCommGroup F] [AddCommGroup E] [AddCommGroup M] [AddCommGroup N] where
  ψ : ((ℕ × ℕ) →₀ L) →+ M
  ρ : M →+ N
  d : F →+ E
  π : E →+ N
  kills : ∀ x, (∀ i, x i ∈ boundaries W) → ψ x = 0
  reductions : ∀ x, ψ x = 0 → ∀ i, ∀ a : ℕ, 0 < a →
       ∃ y, x i - (p^a : ℕ) • y ∈ boundaries W
  exactAtM : ∀ z, ρ z = 0 → ∃ y, ψ y = z
  onto : Function.Surjective π
  exactAtE : ∀ x, π x = 0 ↔ ∃ y, d y = x
  regular : Function.Injective (fun x : E => p • x)
  lifts : ∀ y, (∃ x, d y = p • x) → ∃ z t, d z = 0 ∧ y = z + p • t
omit [Module.Free (PadicInt p) V] in
theorem formula (W : ι → Submodule D V) (data : Data W F E M N) :
    Nonempty (((ℕ × ℕ) →₀ torsion (L ⧸ boundaries W)) ≃+ torsion M) := by
  sorry
theorem threshold {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module.Finite ℚ Q]
    (U : ι → Submodule ℚ Q) (W : ι → Submodule D V) (data : Data W F E M N)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hW : ∀ i, finrank D (W i) ≤ finrank ℚ (U i) - 1)
    (hs : ∀ i, ∃ r : V →ₗ[D] W i, r.comp (W i).subtype = LinearMap.id)
    (z : M) (hz : z ∈ torsion M) (hne : z ≠ 0) : 6 ≤ finrank ℚ Q := by
  sorry
end PlaneLines
namespace PairFactors
open AddCommGroup
variable {ι : Type} (p : ℕ) [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "T" => (D × D × D)
/-- The coordinates are ZZ, ZU, UZ after the horizontal UU relation. -/
noncomputable def row (a b : ℕ) : T :=
  ((p:D)^a * (p:D)^b, -(p:D)^a, -(p:D)^b)
noncomputable def primitive (a b : ℕ) : T :=
  ((p:D)^(max a b), -(p:D)^(a-min a b), -(p:D)^(b-min a b))
theorem factor (a b : ℕ) :
    (p:D)^min a b • primitive p a b = row p a b := by
  sorry
noncomputable def place (a b : ι → ℕ) : (ι → D) →ₗ[D] (ι → T) where
  toFun x i := x i • primitive p (a i) (b i)
  map_add' x y := by ext i <;> simp [add_smul]
  map_smul' c x := by ext i <;> simp [mul_smul]
noncomputable def selectCoord (a b : ι → ℕ) : (ι → T) →ₗ[D] (ι → D) where
  toFun x i := if a i ≤ b i then -(x i).2.1 else -(x i).2.2
  map_add' x y := by funext i; by_cases h : a i ≤ b i <;> simp [h,add_comm]
  map_smul' c x := by funext i; by_cases h : a i ≤ b i <;> simp [h]
noncomputable def blocks (a b : ι → ℕ) : (ι → D) →ₗ[D] (ι → T) where
  toFun x i := x i • row p (a i) (b i)
  map_add' x y := by ext i <;> simp [add_smul]
  map_smul' c x := by ext i <;> simp [mul_smul]
theorem normal (a b : ι → ℕ) (x : ι → D) :
    blocks p a b x = place p a b (fun i => (p:D)^min (a i) (b i) * x i) := by
  sorry
theorem saturation (a b : ι → ℕ) (z : ι → T) (n : ℕ) (hn : 0 < n)
    (h : n • z ∈ LinearMap.range (blocks p a b)) :
    place p a b (selectCoord p a b z) = z := by
  sorry
theorem elementary_divisors [Finite ι] (a b : ι → ℕ) :
    Nonempty (((i : ι) → ZMod (p ^ min (a i) (b i))) ≃+
      torsion ((ι → T) ⧸ LinearMap.range (blocks p a b))) := by
  sorry
variable {V : Type} [AddCommGroup V] [Module (PadicInt p) V]
noncomputable def wedge (x y : V) := exteriorPower.ιMulti D 2 ![x,y]
theorem wedge_row (a b : ℕ) (U V' Z Y : V) :
    wedge p ((p:D)^a • Z - U) ((p:D)^b • Y - V') - wedge p U V' =
      (row p a b).1 • wedge p Z Y + (row p a b).2.1 • wedge p Z V' +
        (row p a b).2.2 • wedge p U Y := by
  sorry
end PairFactors
namespace LocalSteps
theorem descend {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (L : (ι → K) →ₗ[K] V) (k : ℕ → Subfield K) (hk : Antitone k)
    (h : ∀ x, L x = 0 → (∀ i n, x i ∈ k n) → x = 0) :
    ∃ n : ℕ, ∀ x, L x = 0 → (∀ i, x i ∈ k n) → x = 0 := by
  sorry
section Patching
variable {A B X Y G Z M N : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G] [AddCommGroup Z]
  [AddCommGroup M] [AddCommGroup N]
theorem patch (m : ℕ) (res : X →+ Y) (i : A →+ B)
    (δ : X →+ A) (δ' : Y →+ B) (j : A →+ M) (j' : B →+ M)
    (g : G →+ X) (g' : G →+ Y) (red : Y →+ Z)
    (nat₁ : ∀ x, δ' (res x) = i (δ x)) (nat₂ : ∀ a, j' (i a) = j a)
    (nat₃ : ∀ v, res (g v) = g' v)
    (ex₁ : ∀ a, j a = 0 → ∃ x, δ x = a)
    (ex₂ : ∀ y, δ' y = 0 → ∃ v, g' v = y)
    (cx : ∀ y, j' (δ' y) = 0) (zero : ∀ z : Z, m • z = 0)
    (y : Y) (a : A) (b : B) (hab : δ' y = i a + m • b)
    (hb : ∃ y', δ' y' = b) :
    ∃ x, red (res x) = red y := by
  sorry
theorem divide_cycle (m : ℕ) (d : M →+ N) (x : M →+ M) (y : N →+ N)
    (comm : ∀ u, d (x u) = y (d u)) (reg : Function.Injective y)
    (modreg : ∀ u v, x u = m • v → ∃ w, u = m • w)
    (z u v : M) (hc : d (x u) = 0) (he : x z - x u = m • v) :
    ∃ w t, d w = 0 ∧ z = w + m • t := by
  sorry
end Patching
variable {R : Type} [CommRing R]
theorem regular_pair (x y : R) (hx : Function.Injective (fun a => x*a))
    (hy : ∀ b, x ∣ y*b → x ∣ b) :
    (∀ a b, x*a + y*b = 0 → ∃ z, a = -(y*z) ∧ b = x*z) ∧
      ∀ z, -(y*z) = 0 → x*z = 0 → z = 0 := by
  sorry
theorem clear (R : Type) [CommRing R] (x : R) (a b : R)
    (h : algebraMap R (Localization.Away x) a =
      algebraMap R (Localization.Away x) b) :
    ∃ n : ℕ, x^n * a = x^n * b := by
  sorry
end LocalSteps
namespace CosetTensor
open TensorProduct TensorBalance
variable {D A B C S I J : Type} [CommRing D] [Ring A] [Ring B] [Ring C] [Ring S]
  [Algebra D A] [Algebra D B] [Algebra D C] [Algebra D S]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
/-- A right coset basis of S over C, represented inside B, and an independent
left-module basis on the second copy. The coefficient matrix expresses right
multiplication by an element of B in the first basis. -/
structure Cosets (σ : A →ₐ[D] C) (τ : B →ₐ[D] S) (I J : Type)
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  incl : C →ₐ[D] S
  sub : A →ₐ[D] B
  comm : ∀ a, incl (σ a) = τ (sub a)
  t : I → B
  i₀ : I
  one : t i₀ = 1
  u : J → S
  l : I → S →+ C
  r : J → S →+ C
  unit : ∀ i x, l i (incl x) = if i = i₀ then x else 0
  left : ∀ j k y, r j (incl y * u k) = if j = k then y else 0
  sumL : ∀ x, (∑ i, incl (l i x) * τ (t i)) = x
  sumR : ∀ x, (∑ j, incl (r j x) * u j) = x
  linear : ∀ j a y, r j (incl (σ a) * y) = σ a * r j y
  matrix : ∀ b, ∃ m : I → I → A,
    (∀ i, t i * b = ∑ k, sub (m i k) * t k) ∧
    ∀ x k, l k (x * τ b) = ∑ i, l i x * σ (m i k)
variable {σ : A →ₐ[D] C} {τ : B →ₐ[D] S}
abbrev Space (σ : A →ₐ[D] C) := (C ⊗[D] C) ⧸ relations D A C σ
noncomputable def pair (σ : A →ₐ[D] C) (x y : C) : Space σ :=
  (relations D A C σ).mkQ (x ⊗ₜ[D] y)
variable (c : Cosets σ τ I J)
include c in
theorem decompose : Nonempty (Space τ ≃+ (J → Space σ)) := by
  sorry
omit [DecidableEq I] in
theorem transfer (σ₀ : A →ₐ[D] S) (τ : B →ₐ[D] S)
    (sub : A →ₐ[D] B) (comm : ∀ a, σ₀ a = τ (sub a))
    (u v : I → S) (inv : ∀ i, v i * u i = 1)
    (ht : ∀ i, ∃ b, v i = τ b)
    (hm : ∀ b, ∃ m : I → I → A,
      (∀ i, τ b * v i = ∑ k, v k * σ₀ (m k i)) ∧
      ∀ k, u k * τ b = ∑ i, σ₀ (m k i) * u i) :
    ∃ (π : Space σ₀ →+ Space τ) (T : Space τ →+ Space σ₀),
      (∀ a b, T (pair τ a b) = ∑ i, pair σ₀ (a * v i) (u i * b)) ∧
      ∀ z, π (T z) = Fintype.card I • z := by
  sorry
end CosetTensor
namespace OrderTransfer
variable {M N I : Type} [AddCommGroup M] [AddCommGroup N]
variable (p a : ℕ) [hp : Fact p.Prime]
/-- Elements with an (a-1)-fold p-root killed by p. -/
def layer (N : Type) [AddCommGroup N] : AddSubgroup N where
  carrier := {y | p • y = 0 ∧ ∃ x, (p^(a-1) : ℕ) • x = y}
  zero_mem' := ⟨smul_zero _,0,smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨h,x,rfl⟩ ⟨k,y,rfl⟩
    exact ⟨by rw [smul_add,h,k,zero_add],x+y,smul_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨h,x,rfl⟩
    exact ⟨by rw [smul_neg,h,neg_zero],-x,smul_neg _ _⟩
omit hp in
theorem finite_layers (h : Finite (layer p a N)) (k : ℕ) :
    {y : N | (p^k : ℕ) • y = 0 ∧ ∃ x, (p^(a-1) : ℕ) • x = y}.Finite := by
  sorry
omit hp in
theorem detect_infinite [Finite I] (e : ℕ) (u : ℕ → I → N)
    (hu : ∀ n, (p^e : ℕ) • u n = 0)
    (hin : Function.Injective (fun n => (p^(a-1) : ℕ) • u n)) :
    Infinite (layer p a N) := by
  sorry
theorem lift_layer (ha : 0 < a) [Infinite (layer p a N)] :
    ∃ g : (ℕ →₀ ZMod (p^a)) →+ N, Function.Injective g := by
  sorry
theorem survive [Finite I] (ha : 0 < a) (C l : ℕ) (hl : l ∣ p^C)
    (f : ((ℕ × ℕ) →₀ ZMod (p^(a+C))) →+ M) (hf : Function.Injective f)
    (T : M →+ (I → N)) (π : (I → N) →+ M) (ht : ∀ x, π (T x) = l • x) :
    ∃ g : (ℕ →₀ ZMod (p^a)) →+ N, Function.Injective g := by
  sorry
omit hp in
theorem index_bound (b d : ℕ)
    (q : (Fin (6*d) → ZMod (p^(b+2))) →+ M) (hq : Function.Surjective q) :
    Nat.card M ∣ p^(6*d*(b+2)) := by
  sorry
end OrderTransfer
namespace GeneratorAction
def shift (p : ℕ) := if p = 2 then 2 else 1
def step (p : ℕ) := 1 + p ^ shift p
variable (p : ℕ) [hp : Fact p.Prime]
theorem order (b n : ℕ) :
    1 ≡ step p ^ n [MOD p ^ (shift p + b)] ↔ p^b ∣ n := by
  sorry
theorem residues (b : ℕ) :
    ∃ e : Equiv.Perm (Fin (p^b)), ∀ i, step p ^ i.val ≡
      1 + p^(shift p) * (e i).val [MOD p^(shift p+b)] := by
  sorry
variable {K : Type} [Field K]
theorem orthogonal (b : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ (p^(shift p+b)))
    (i t : Fin (p^b)) :
    (∑ j : Fin (p^b), (ζ^t.val / ζ^i.val) ^ (step p ^ j.val)) =
      if t = i then ((p^b : ℕ) : K) else 0 := by
  sorry
def polynomial (m : ℕ) (z : K) :=
  ∑ j ∈ Finset.range p, ∑ t ∈ Finset.range (j*m), z^t
theorem clear_factor (m : ℕ) (z : K) (h : IsPrimitiveRoot (z^m) p) :
    polynomial p m z * (1-z) = (p:K) := by
  sorry
theorem recover_word (m : ℕ) (z v : K) (h : IsPrimitiveRoot (z^m) p) :
    -(polynomial p m z * polynomial p m (z ^ step p)) *
      ((z-1)*(1-z ^ step p)*v) = (p:K)^2*v := by
  sorry
end GeneratorAction
