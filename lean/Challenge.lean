module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
/-!
# Torsion in an algebraic tensor of completed group rings
Target adapts @romechenko's statement of MathOverflow 300445 in Open Math Agents.
The plane results below use the algebraic tensor and the actual integral line lattices.
-/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace OMA.S_mo_300445
variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
/-- Group algebra of G/U. -/ abbrev Stage (U : OpenNormalSubgroup G) := MonoidAlgebra R (G ⧸ U.toSubgroup)
/-- Map induced by G/U → G/V. -/
def transition {U V : OpenNormalSubgroup G} (h : U ≤ V) : Stage R U →ₐ[R] Stage R V
    := MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G)
    (fun _ hx => h hx))
/-- Inverse limit of the quotient group algebras with coordinatewise operations. -/
def Completed (G : Type) [Group G] [TopologicalSpace G] :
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
/-- The compatible family of basis elements representing g. -/
def groupElement (g : G) : Completed R G :=
  ⟨fun U => MonoidAlgebra.of R (G ⧸ U.toSubgroup) (QuotientGroup.mk' U.toSubgroup g), by
    intro U V h
    simp [transition]; rfl⟩
/-- Algebraic span of the balancing relations for individual elements of Γ. -/
def balancedRelations (Γ : Subgroup G) : Submodule R (Completed R G ⊗[R] Completed R G)
    := Submodule.span R {t | ∃ (a b : Completed R G) (γ : Γ), t = ((a * groupElement R (γ :
    G)) ⊗ₜ[R] b) - (a ⊗ₜ[R] (groupElement R (γ : G) * b))}
/-- Universal saturation of these relations for dense finitely generated subgroups of pro-p groups. -/
def Target : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], (∀ U :
    OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) → ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ :
    Set G) → ∀ (n : ℕ) (x : Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G), 0 < n →
    n • x ∈ balancedRelations (PadicInt p) Γ → x ∈ balancedRelations (PadicInt p) Γ
end OMA.S_mo_300445
open OMA.S_mo_300445
namespace TensorBalance
variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
/-- The multiplicative map sending g to its family of basis elements. -/
def elementHom : G →* Completed R G where
  toFun := groupElement R
  map_one' := Subtype.ext (funext fun U =>
    (map_one ((MonoidAlgebra.of R _).comp (QuotientGroup.mk' U.toSubgroup))))
  map_mul' g h := Subtype.ext (funext fun U =>
    (map_mul ((MonoidAlgebra.of R _).comp (QuotientGroup.mk' U.toSubgroup)) g h))
/-- Linear extension of the subgroup inclusion. -/
def incl : MonoidAlgebra R Γ →ₐ[R] Completed R G := MonoidAlgebra.lift R _ Γ ((elementHom R).comp Γ.subtype)
/-- Balancing relations for all elements of the ordinary subgroup ring. -/
def ringRelations : Submodule R (Completed R G ⊗[R] Completed R G) := Submodule.span R {t | ∃ (a b :
    Completed R G) (u : MonoidAlgebra R Γ), t = ((a * incl R Γ u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (incl R Γ u * b))}
variable {H : Type} [CommGroup H] [TopologicalSpace H] (Δ : Subgroup H)
/-- Subgroup-ring action in the commutative case. -/
@[instance_reducible] def groupRingAlgebra : Algebra (MonoidAlgebra R Δ) (Completed R H)
    := (incl R Δ).toRingHom.toAlgebra
attribute [local instance] groupRingAlgebra
/-- The induced action extends the given scalar action. -/
local instance ringTower : IsScalarTower R (MonoidAlgebra R Δ) (Completed R H)
    := IsScalarTower.of_algebraMap_eq fun r => ((incl R Δ).commutes r).symm
section General
variable (R A S : Type) [CommRing R] [Ring A] [Ring S] [Algebra R A] [Algebra R S] (ι : A →ₐ[R] S)
/-- Relation module for the right and left actions induced by ι. -/
def relations : Submodule R (S ⊗[R] S) := Submodule.span R {z | ∃ (a b : S) (u : A), z = ((a * ι u) ⊗ₜ[R] b) -
    (a ⊗ₜ[R] (ι u * b))}
/-- Universal property for biadditive A-balanced maps. -/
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
/-- Quotient by N. -/
abbrev Factor {K M : Type} [CommRing K] [AddCommGroup M] [Module K M] (N : Submodule K M) := M ⧸ N
variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
/-- The algebraic tensor over R[Γ] presented by generators and relations. -/
abbrev RingTensor := Factor (K := R) (M := Completed R G ⊗[R] Completed R G) (ringRelations R Γ)
theorem ring_presentation : IsTensorPresentation R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) := by sorry
theorem relation_space : relations R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) = balancedRelations R Γ
    := by sorry
theorem prime_test (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M] :
    IsAddTorsionFree M ↔ Function.Injective (fun x : M => p • x) := by sorry
end TensorBalance
namespace GroupRingTorsionClaim
theorem counterexample : ¬ OMA.S_mo_300445.Target := by sorry
/-- The additive 2-adic plane in multiplicative notation. -/
abbrev Plane := Multiplicative (PadicInt 2 × PadicInt 2)
/-- The completed group ring of the 2-adic plane. -/ abbrev Series := ↥(Completed (PadicInt 2) Plane)
theorem balance_span (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G) :
    balancedRelations R Γ = TensorBalance.ringRelations R Γ := by sorry
/-- Module quotient by N. -/
abbrev Modulo {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M) := M ⧸ N
theorem torsion_criterion (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ :
    Subgroup G) : (∀ (n : ℕ) (x : Completed R G ⊗[R] Completed R G), 0 < n → n • x ∈ balancedRelations R Γ →
    x ∈ balancedRelations R Γ) ↔ IsAddTorsionFree (Modulo (R := R) (M := Completed R G ⊗[R] Completed R G)
    (TensorBalance.ringRelations R Γ)) := by sorry
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
theorem comparison (R : Type) [CommRing R] {H : Type} [CommGroup H] [TopologicalSpace H] (Δ : Subgroup H) :
    ∃ π : (Completed R H ⊗[R] Completed R H) →ₗ[R] (Completed R H ⊗[MonoidAlgebra R Δ] Completed R H),
    (∀ a b : Completed R H, π (a ⊗ₜ[R] b) = a ⊗ₜ[MonoidAlgebra R Δ] b) ∧ Function.Surjective π ∧
    π.ker = balancedRelations R Δ := by sorry
theorem binary_family : ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧ Nonempty
    (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧ ∃ z : ℕ × ℕ → (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series), (∀ i,
    (2 : ℕ) • z i = 0) ∧ ∀ s : Finset (ℕ × ℕ), s.Nonempty → ∀ w, ∑ t ∈ s, z t ≠ (2 : ℕ) • w := by sorry
theorem direct_sum : ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧ Nonempty (Multiplicative
    (Fin 6 → ℤ) ≃* Γ) ∧ ∃ f : ((ℕ × ℕ) →₀ ZMod 2) →+ (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series),
    Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ (2 : ℕ) • w := by sorry
/-- Additive torsion-freeness of the balanced tensor in Jaikin's question. -/
def Original : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], (∀ U :
    OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) → ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ :
    Set G) → IsAddTorsionFree (TensorBalance.RingTensor (PadicInt p) Γ)
theorem catalogue_iff_original : Target ↔ Original := by sorry
theorem original_false : ¬ Original := by sorry
theorem actual_torsion : ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
    Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧ ¬ IsAddTorsionFree (Series ⊗[MonoidAlgebra (PadicInt 2) Γ]
    Series) := by sorry
set_option synthInstance.maxSize 768 in
set_option synthInstance.maxHeartbeats 90000 in
theorem arbitrary_order (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) :
    let G := Multiplicative (PadicInt p × PadicInt p)
    IsMulTorsionFree G ∧
    (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
    ∃ Γ : Subgroup G, Group.FG Γ ∧ Dense (Γ : Set G) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ f : (ℕ →₀ ZMod (p^e)) →+
          (Completed (PadicInt p) G ⊗[MonoidAlgebra (PadicInt p) Γ] Completed (PadicInt p) G),
        Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w, f u ≠ (p^e) • w := by sorry
theorem countable_avoidance (R A ι : Type) [CommRing R] [Countable R] [CommRing A] [Algebra R A]
    [IsNoetherianRing A] (f : ι → A) (hf : ∀ i j, i ≠ j → IsUnit (f i - f j)) : {i | ¬ IsRegular (f i ⊗ₜ[R]
    (1 : A) - (1 : A) ⊗ₜ[R] f i)}.Countable := by sorry
/-- Addition inherited by a subalgebra. -/
local instance (priority := 2000) subalgebraAdd (R A : Type) [CommRing R] [Ring A] [Algebra R A] :
    AddSubmonoidClass (Subalgebra R A) A := Subalgebra.instSubsemiringClass.toAddSubmonoidClass
/-- Algebraic tensor over the ordinary subgroup ring, including for nonabelian G. -/
abbrev BalancedTensor (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ :
    Subgroup G) := Modulo (R := R) (M := Completed R G ⊗[R] Completed R G) (balancedRelations R Γ)
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000
theorem product_summand (R : Type) [CommRing R] {G H : Type} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (Γ : Subgroup G) (Δ : Subgroup H) : ∃ (i : BalancedTensor R Γ
    →ₗ[R] BalancedTensor R (Γ.prod Δ)) (π : BalancedTensor R (Γ.prod Δ) →ₗ[R] BalancedTensor R Γ),
    Function.LeftInverse π i := by sorry
theorem open_formula (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (Γ U : Subgroup G) (hd : Dense (Γ : Set G)) (ho : IsOpen (U : Set G)) :
    Nonempty (BalancedTensor R Γ ≃ₗ[R] ((G ⧸ U) → BalancedTensor R (Γ.comap U.subtype))) := by sorry
theorem inside_formula (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G) (ho : IsOpen (U : Set G)) (Λ : Subgroup U) :
    Nonempty (BalancedTensor R (Λ.map U.subtype) ≃ₗ[R] ((G ⧸ U) × (G ⧸ U) → BalancedTensor R Λ)) := by sorry
theorem finite_torsion_free (R : Type) [CommRing R] [IsAddTorsionFree R] {G :
    Type} [Group G] [TopologicalSpace G] [Finite G] [T1Space G] (Γ : Subgroup G) (hd : Dense (Γ : Set G)) :
    IsAddTorsionFree (BalancedTensor R Γ) := by sorry
theorem survive_subgroup (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Δ : Subgroup G) (Λ : Subgroup Δ) [Λ.FiniteIndex] (hd : Dense (Δ :
    Set G)) (p : ℕ) [Fact p.Prime] (a C : ℕ) (ha : 0 < a) (hl : Λ.index ∣ p^C) (h : ∃ f : (ℕ →₀ ZMod
    (p^(a+C))) →+ BalancedTensor R Δ, Function.Injective f) : ∃ f : (ℕ →₀ ZMod (p^a)) →+ BalancedTensor R
    ((Λ.map Δ.subtype).subgroupOf (Λ.map Δ.subtype).topologicalClosure), Function.Injective f := by sorry
theorem plane_power_series (p : ℕ) [Fact p.Prime] :
    let G := Multiplicative (PadicInt p × PadicInt p)
    ∃ F : Completed (PadicInt p) G ≃ₐ[PadicInt p] MvPowerSeries Bool (PadicInt p),
      F (groupElement (PadicInt p) (Multiplicative.ofAdd ((1 : PadicInt p),(0 : PadicInt p)))) =
        1 + MvPowerSeries.X false ∧
      F (groupElement (PadicInt p) (Multiplicative.ofAdd ((0 : PadicInt p),(1 : PadicInt p)))) =
        1 + MvPowerSeries.X true ∧
      ∀ d, Continuous (fun g : G => MvPowerSeries.coeff d (F (groupElement (PadicInt p) g))) := by sorry
theorem flat_series (B σ : Type) [CommRing B] [Finite σ] [IsNoetherianRing B] : Module.Flat (MvPolynomial σ B)
    (MvPowerSeries σ B) := by sorry
theorem flat_polynomial_tensor (B σ : Type) [CommRing B] [Finite σ] [IsNoetherianRing B] :
    Module.Flat (MvPowerSeries σ B) (MvPowerSeries σ B ⊗[MvPolynomial σ B] MvPowerSeries σ B) := by sorry
theorem polynomial_tensor_torsion_free (B σ : Type) [CommRing B] [Finite σ] [IsNoetherianRing B]
    [IsAddTorsionFree B] : IsAddTorsionFree (MvPowerSeries σ B ⊗[MvPolynomial σ B] MvPowerSeries σ B)
    := by sorry
theorem fixed_two (p : ℕ) [Fact p.Prime] : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧ (∀ U :
    OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧ IsMulTorsionFree G ∧ (∃ K : Subgroup G, IsOpen (K :
    Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧ ∀ a : ℕ, 0 < a → ∃ Γ : Subgroup G, (∃ x y : G,
    Γ = Subgroup.closure {x,y}) ∧ Dense (Γ : Set G) ∧ ∃ f : (ℕ →₀ ZMod (p^a)) →+ BalancedTensor (PadicInt p)
    Γ, Function.Injective f := by sorry
theorem generator_coordinates {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime] (hpro : ∀ U :
    OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) (g : G) (hd : Dense (Subgroup.zpowers g :
    Set G)) (hg : ¬ IsOfFinOrder g) : ∃ f : G ≃* Multiplicative (PadicInt p), Continuous f ∧
    Continuous f.symm ∧ f g = Multiplicative.ofAdd 1 := by sorry
theorem one_generator {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime] (hpro : ∀ U : OpenNormalSubgroup G,
    IsPGroup p (G ⧸ U.toSubgroup)) (g : G) (hd : Dense (Subgroup.zpowers g : Set G)) :
    IsAddTorsionFree (BalancedTensor (PadicInt p) (Subgroup.zpowers g)) := by sorry
theorem minimum_two (p : ℕ) [Fact p.Prime] : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧ (∀ U :
    OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧ IsMulTorsionFree G ∧ (∃ K : Subgroup G,
    IsOpen (K : Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧ ∀ a : ℕ, 0 < a → ∃ Γ : Subgroup G,
    (∃ x y : G, Γ = Subgroup.closure {x,y}) ∧ (∀ g : G, Γ ≠ Subgroup.zpowers g) ∧ Dense (Γ : Set G) ∧ ∃ f :
    (ℕ →₀ ZMod (p^a)) →+ BalancedTensor (PadicInt p) Γ, Function.Injective f := by sorry
end GroupRingTorsionClaim
namespace IntegralGrid
variable {E : Type} [CommRing E]
theorem binomial_remainder (m : ℕ) (z : E) : ∃ g : E, (1 + z) ^ m - 1 = (m : E) * z + z ^ 2 * g := by sorry
theorem entry_identities (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    let H₁ := m * (q * B₁) + (q * B₁) ^ 2 * g₁
    let H₂ := m * (q * B₂) + (q * B₂) ^ 2 * g₂
    q * T = H₁ * C₂ - H₂ * C₁ ∧
    v * T = H₁ * B₂ - H₂ * B₁ ∧
    T = v * C₁ * C₂ * (B₁ * g₁ - B₂ * g₂) := by sorry
theorem annihilation (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂)
    (h₃ : m * (q * B₁) + (q * B₁) ^ 2 * g₁ = 0)
    (h₄ : m * (q * B₂) + (q * B₂) ^ 2 * g₂ = 0) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    q * T = 0 ∧ v * T = 0 ∧ m * T = 0 := by sorry
theorem direct_sum (m : ℕ) (hm : 1 < m) (x y : E) (z : ℕ × ℕ → E) (h₀ : ∀ t, m • z t = 0) (hx : ∀ i j,
    x ^ (i+1) * z (i,j) = 0) (hy : ∀ i j, y ^ (j+1) * z (i,j) = 0) (ht : ∀ i j, x ^ i * y ^ j * z (i,j) = z
    (0,0)) (hc : ∀ c : ℕ, 0 < c → c < m → ∀ w, c • z (0,0) ≠ m • w) : ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ E, (∀ t,
    f (Finsupp.single t 1) = z t) ∧ Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w : E, f u ≠ m • w := by sorry
end IntegralGrid
namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
theorem lift_independent {S M E : Type} [AddCommGroup S] [AddCommGroup M] [CommRing E] (m :
    ℕ) (hm : 1 < m) (π : S →+ M) (hπ : Function.Surjective π) (P : S →+ E) (hp : ∀ {t}, π t = 0 →
    P t = 0) (hm₀ : (m:E) = 0) (x y : E) (z : ℕ × ℕ → S) (h₀ : ∀ t, m • π (z t) = 0) (hx : ∀ i j,
    x ^ (i+1) * P (z (i,j)) = 0) (hy : ∀ i j, y ^ (j+1) * P (z (i,j)) = 0) (hc : ∀ i j (c : ℕ),
    0 < c → c < m → c • (x ^ i * y ^ j * P (z (i,j))) ≠ 0) : ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ M, (∀ t,
    f (Finsupp.single t 1) = π (z t)) ∧ Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w : M, f u ≠ m • w := by sorry
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
/-- In any integral relation on 1,c,a the coefficient of a vanishes. -/
def Avoid (c a : Dq) : Prop := ∀ i j k : ℤ, (i : Dq) + j * c + k * a = 0 → k = 0
/-- Horizontal element. -/ def hor (a : Dq) : Gq := Multiplicative.ofAdd (a,0)
/-- Vertical element. -/ def ver (a : Dq) : Gq := Multiplicative.ofAdd (0,a)
/-- The group basis in the completion. -/
def ge : Gq →* Sq where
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
/-- Taylor polynomial of degree below n. -/
def cutJet {S : Type} [CommRing S] [Algebra Dq S] (x : S) (n : ℕ) (c : ℕ → Dq) : S := ∑ i ∈ Finset.range n,
    c i • x^i
/-- Expansion at the axis generator to every finite order. -/
def JetAxis {S : Type} [CommRing S] [Algebra Dq S] (f : Dq → S) : Prop := ∀ (a : Dq) (n : ℕ), ∃ (c : ℕ →
    Dq) (u : S), f a-cutJet (f 1-1) n c = (f 1-1)^n*u
theorem pro_prime (U : OpenNormalSubgroup Gq) : IsPGroup p (Gq ⧸ U.toSubgroup) := by sorry
theorem jets_hor : JetAxis (fun a : Dq => ge (hor a)) := by sorry
theorem jets_ver : JetAxis (fun a : Dq => ge (ver a)) := by sorry
variable (m : ℕ)
/-- Six generators for the grid of modulus m. -/
def six (a b c d : Dq) : Set Gq :=
  {hor 1,ver 1,hor (a*(m : Dq)),hor (c*(m : Dq)),hor a * ver (-b),hor c * ver (-d)}
/-- Abstract subgroup generated by the six elements. -/
def gamma (a b c d : Dq) : Subgroup Gq := Subgroup.closure (six m a b c d)
/-- Free abelian group of rank six. -/ abbrev Zsix := Multiplicative (Fin 6 → ℤ)
theorem gamma_fg (a b c d : Dq) : Group.FG (gamma m a b c d) := by sorry
theorem gamma_dense (a b c d : Dq) : Dense (gamma m a b c d : Set Gq) := by sorry
theorem gamma_rank (hm : m ≠ 0) {a b c d : Dq} (hc : Avoid 0 c) (hd : Avoid 0 d) (ha : Avoid c a) (hb :
    Avoid d b) : Nonempty (Zsix ≃* gamma m a b c d) := by sorry
end PrimeGrid
namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
/-- Formal series in two variables. -/ abbrev Series (K : Type) [CommRing K] := MvPowerSeries Bool K
/-- Variable indexed by b. -/ def vr {K : Type} [CommRing K] (b : Bool) : Series K := MvPowerSeries.X b
variable {p e : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
local notation "Dq" => PadicInt p
local notation "Aq" => Series (ZMod (p ^ e))
/-- A character of the additive p-adic integers. -/
structure Powers (f : Dq → A) : Prop where
  zero : f 0 = 1
  add : ∀ a b, f (a+b) = f a * f b
theorem series_sep (v : Bool) (f : Dq → Aq) (h : Powers f) (he : f 1 = 1 + vr v) (hd : ∀ a, vr v ∣ f a - 1) :
    ∀ a b : Dq, a ≠ b → ∃ n : ℕ, f a - f b ∣ vr v ^ n := by sorry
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
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ (p ^ e' : ℕ) • w := by sorry
theorem family (he : 0 < e) : ∃ (Γ : Subgroup Gq) (_ : Group.FG Γ), Dense (Γ : Set Gq) ∧
    Nonempty (Zsix ≃* Γ) ∧ ∃ f : ((ℕ × ℕ) →₀ Kq) →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq), Function.Injective f ∧ ∀ v,
    v ≠ 0 → ∀ w, f v ≠ ordq • w := by sorry
end PrimeGrid
namespace FiniteRelations
open TensorProduct
variable {R M N W : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module R W]
/-- Preservation of the specified finite list of module operations. -/
def Respects (r : Finset R) (s : Finset N) (u : N → W) : Prop := (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s →
    u (x+y) = u x + u y) ∧ (∀ c ∈ r, ∀ x ∈ s, c • x ∈ s → u (c • x) = c • u x)
variable (W)
theorem finite_witness {n k : ℕ} (a : Fin n → M) (b : Fin n → N) (c : Fin k → M) (d : Fin k → N) (h : (∑ i,
    a i ⊗ₜ[R] b i) = ∑ i, c i ⊗ₜ[R] d i) : ∃ (r : Finset R) (s : Finset N), ∀ u : N → W, Respects r s u →
    (∑ i, a i ⊗ₜ[R] u (b i)) = ∑ i, c i ⊗ₜ[R] u (d i) := by sorry
variable {A ι : Type} [CommRing A] [Algebra R A]
variable (R)
theorem countable_bad [Countable R] [IsNoetherianRing A] (f : ι → A) (hf : ∀ i j, i ≠ j → IsUnit (f i -
    f j)) : {i | ∃ z : A ⊗[R] A, z ≠ 0 ∧ (f i ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] f i) * z = 0}.Countable := by sorry
end FiniteRelations
namespace PlaneSupport
open AddCommGroup Module
variable {ι F C M N : Type} [AddCommGroup F] [AddCommGroup C] [AddCommGroup M] [AddCommGroup N]
theorem direct_torsion : Nonempty ((ι →₀ torsion C) ≃+ torsion (ι →₀ C)) := by sorry
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
omit hp in
theorem lift_cycles (d : F →+ M) (π : M →+ N) (hπ : Function.Surjective π) (hex : ∀ x, π x = 0 ↔ ∃ y,
    d y = x) (hreg : Function.Injective (fun x : M => p • x)) (hlift : ∀ y, (∃ x, d y = p • x) → ∃ z t,
    d z = 0 ∧ y = z + p • t) : Function.Injective (fun x : N => p • x) := by sorry
theorem no_torsion [Module (PadicInt p) N] (h : Function.Injective (fun x : N => p • x)) (x : N) (hx :
    x ∈ torsion N) : x = 0 := by sorry
variable {V : Type} [AddCommGroup V] [Module (PadicInt p) V] [Module.Finite (PadicInt p) V]
theorem separated (x : V) (h : ∀ a : ℕ, 0 < a → ∃ y, x = (p^a : ℕ) • y) : x = 0 := by sorry
theorem recover [Module (PadicInt p) N] (B : Submodule D V) (ψ : (ι →₀ V) →+ M) (ρ : M →+ N) (hB :
    ∀ x, (∀ i, x i ∈ B) → ψ x = 0) (hred : ∀ x, ψ x = 0 → ∀ i, ∀ a : ℕ, 0 < a → ∃ y, x i - (p^a :
    ℕ) • y ∈ B) (hex : ∀ z, ρ z = 0 → ∃ y, ψ y = z) (hreg : Function.Injective (fun z : N => p • z)) :
    Nonempty ((ι →₀ torsion (V ⧸ B)) ≃+ torsion M) := by sorry
end PlaneSupport
namespace PlaneLines
open Module
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
variable {V ι : Type} [AddCommGroup V] [Module (PadicInt p) V] [Module.Free (PadicInt p) V] [Module.Finite
    (PadicInt p) V]
/-- Image of the exterior square of W. -/
def line (W : Submodule D V) : Submodule D (⋀[D]^2 V) := LinearMap.range (exteriorPower.map 2 W.subtype)
/-- Sum of the line images. -/
def boundaries (W : ι → Submodule D V) : Submodule D (⋀[D]^2 V) := ⨆ i, line (W i)
theorem small (W : Submodule D V) (h : finrank D W ≤ 1) : line W = ⊥ := by sorry
omit [Module.Finite (PadicInt p) V] in
theorem line_saturated (W : Submodule D V) (r : V →ₗ[D] W) (hr : r.comp W.subtype = LinearMap.id) (x :
    ⋀[D]^2 V) (h : p • x ∈ line W) : x ∈ line W := by sorry
variable {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module.Finite ℚ Q]
theorem rank_five_quotient (U : ι → Submodule ℚ Q) (W : ι → Submodule D V) (hd : ∀ i j, i ≠ j →
    Disjoint (U i) (U j)) (hW : ∀ i, finrank D (W i) ≤ finrank ℚ (U i) - 1) (hs : ∀ i, ∃ r : V →ₗ[D] W i,
    r.comp (W i).subtype = LinearMap.id) (hQ : finrank ℚ Q ≤ 5) : ∀ z ∈ AddCommGroup.torsion ((⋀[D]^2 V)
    ⧸ boundaries W), z = 0 := by sorry
end PlaneLines
namespace PlaneLines
open Module AddCommGroup
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
variable {V ι F E M N : Type} [AddCommGroup V] [Module (PadicInt p) V] [Module.Free (PadicInt p) V]
    [Module.Finite (PadicInt p) V] [AddCommGroup F] [AddCommGroup E] [AddCommGroup M] [AddCommGroup N] [Module
    (PadicInt p) N]
local notation "L" => (⋀[D]^2 V)
/-- Exactness, lifting and separation data for the abstract plane reduction. -/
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
theorem formula (W : ι → Submodule D V) (data : Data W F E M N) : Nonempty (((ℕ × ℕ) →₀ torsion
    (L ⧸ boundaries W)) ≃+ torsion M) := by sorry
theorem threshold {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module.Finite ℚ Q] (U : ι → Submodule ℚ Q) (W :
    ι → Submodule D V) (data : Data W F E M N) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hW : ∀ i, finrank D
    (W i) ≤ finrank ℚ (U i) - 1) (hs : ∀ i, ∃ r : V →ₗ[D] W i, r.comp (W i).subtype = LinearMap.id) (z :
    M) (hz : z ∈ torsion M) (hne : z ≠ 0) : 6 ≤ finrank ℚ Q := by sorry
end PlaneLines
namespace PairFactors
open AddCommGroup
variable {ι : Type} (p : ℕ) [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "T" => (D × D × D)
/-- The ZZ, ZU, UZ coordinates after eliminating UU. -/
def row (a b : ℕ) : T := ((p:D)^a * (p:D)^b, -(p:D)^a, -(p:D)^b)
/-- The row with its common power of p removed. -/
def primitive (a b : ℕ) : T := ((p:D)^(max a b), -(p:D)^(a-min a b), -(p:D)^(b-min a b))
theorem factor (a b : ℕ) : (p:D)^min a b • primitive p a b = row p a b := by sorry
/-- Insertion of the primitive rows. -/
def place (a b : ι → ℕ) : (ι → D) →ₗ[D] (ι → T) where
  toFun x i := x i • primitive p (a i) (b i)
  map_add' x y := by ext i <;> simp [add_smul]
  map_smul' c x := by ext i <;> simp [mul_smul]
/-- A signed unit coordinate of each primitive row. -/
def selectCoord (a b : ι → ℕ) : (ι → T) →ₗ[D] (ι → D) where
  toFun x i := if a i ≤ b i then -(x i).2.1 else -(x i).2.2
  map_add' x y := by funext i; by_cases h : a i ≤ b i <;> simp [h,add_comm]
  map_smul' c x := by funext i; by_cases h : a i ≤ b i <;> simp [h]
/-- Block relation map before normalization. -/
def blocks (a b : ι → ℕ) : (ι → D) →ₗ[D] (ι → T) where
  toFun x i := x i • row p (a i) (b i)
  map_add' x y := by ext i <;> simp [add_smul]
  map_smul' c x := by ext i <;> simp [mul_smul]
/-- Reduction of each coordinate modulo its prescribed prime power. -/
def reduce (a b : ι → ℕ) : (ι → D) →+ ((i : ι) → ZMod (p ^ min (a i) (b i))) where
  toFun x i := PadicInt.toZModPow _ (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' x y := by funext i; exact map_add _ _ _
theorem normal (a b : ι → ℕ) (x : ι → D) : blocks p a b x = place p a b (fun i => (p:D)^min (a i) (b i) * x i)
    := by sorry
theorem saturation (a b : ι → ℕ) (z : ι → T) (n : ℕ) (hn : 0 < n) (h : n • z ∈ LinearMap.range
    (blocks p a b)) : place p a b (selectCoord p a b z) = z := by sorry
theorem elementary_divisors [Finite ι] (a b : ι → ℕ) : Nonempty (((i : ι) → ZMod (p ^ min (a i) (b i)))
    ≃+ torsion ((ι → T) ⧸ LinearMap.range (blocks p a b))) := by sorry
variable {V : Type} [AddCommGroup V] [Module (PadicInt p) V]
/-- Exterior product. -/ def wedge (x y : V) := exteriorPower.ιMulti D 2 ![x,y]
theorem wedge_row (a b : ℕ) (U V' Z Y : V) : wedge p ((p:D)^a • Z - U) ((p:D)^b • Y - V') - wedge p U V' =
    (row p a b).1 • wedge p Z Y + (row p a b).2.1 • wedge p Z V' + (row p a b).2.2 • wedge p U Y := by sorry
end PairFactors
namespace LocalSteps
theorem descend {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] (L : (ι → K) →ₗ[K] V) (k :
    ℕ → Subfield K) (hk : Antitone k) (h : ∀ x, L x = 0 → (∀ i n, x i ∈ k n) → x = 0) : ∃ n : ℕ, ∀ x,
    L x = 0 → (∀ i, x i ∈ k n) → x = 0 := by sorry
section Patching
variable {A B X Y G Z M N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup G] [AddCommGroup Z] [AddCommGroup M] [AddCommGroup N]
theorem patch (m : ℕ) (res : X →+ Y) (i : A →+ B) (δ : X →+ A) (δ' : Y →+ B) (j : A →+ M) (j' :
    B →+ M) (g : G →+ X) (g' : G →+ Y) (red : Y →+ Z) (nat₁ : ∀ x, δ' (res x) = i (δ x)) (nat₂ : ∀ a,
    j' (i a) = j a) (nat₃ : ∀ v, res (g v) = g' v) (ex₁ : ∀ a, j a = 0 → ∃ x, δ x = a) (ex₂ : ∀ y, δ' y = 0 →
    ∃ v, g' v = y) (cx : ∀ y, j' (δ' y) = 0) (zero : ∀ z : Z, m • z = 0) (y : Y) (a : A) (b : B) (hab :
    δ' y = i a + m • b) (hb : ∃ y', δ' y' = b) : ∃ x, red (res x) = red y := by sorry
theorem divide_cycle (m : ℕ) (d : M →+ N) (x : M →+ M) (y : N →+ N) (comm : ∀ u, d (x u) = y (d u)) (reg :
    Function.Injective y) (modreg : ∀ u v, x u = m • v → ∃ w, u = m • w) (z u v : M) (hc : d (x u) = 0) (he :
    x z - x u = m • v) : ∃ w t, d w = 0 ∧ z = w + m • t := by sorry
end Patching
variable {R : Type} [CommRing R]
theorem regular_pair (x y : R) (hx : Function.Injective (fun a => x*a)) (hy : ∀ b, x ∣ y*b → x ∣ b) : (∀ a b,
    x*a + y*b = 0 → ∃ z, a = -(y*z) ∧ b = x*z) ∧ ∀ z, -(y*z) = 0 → x*z = 0 → z = 0 := by sorry
theorem clear (R : Type) [CommRing R] (x : R) (a b : R) (h : algebraMap R (Localization.Away x)
    a = algebraMap R (Localization.Away x) b) : ∃ n : ℕ, x^n * a = x^n * b := by sorry
end LocalSteps
namespace CosetTensor
open TensorProduct TensorBalance
variable {D A B C S I J : Type} [CommRing D] [Ring A] [Ring B] [Ring C] [Ring S] [Algebra D A] [Algebra D B]
    [Algebra D C] [Algebra D S] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
/-- Left and right coset coordinates for the ring maps and their multiplication rules. -/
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
/-- Quotient presenting the balanced tensor. -/ abbrev Space (σ : A →ₐ[D] C) := (C ⊗[D] C) ⧸ relations D A C σ
/-- Class of a pure tensor. -/
def pair (σ : A →ₐ[D] C) (x y : C) : Space σ := (relations D A C σ).mkQ (x ⊗ₜ[D] y)
variable (c : Cosets σ τ I J)
include c in
theorem decompose : Nonempty (Space τ ≃+ (J → Space σ)) := by sorry
omit [DecidableEq I] in
theorem transfer (σ₀ : A →ₐ[D] S) (τ : B →ₐ[D] S) (sub : A →ₐ[D] B) (comm : ∀ a, σ₀ a = τ (sub a)) (u v :
    I → S) (inv : ∀ i, v i * u i = 1) (ht : ∀ i, ∃ b, v i = τ b) (hm : ∀ b, ∃ m : I → I → A, (∀ i,
    τ b * v i = ∑ k, v k * σ₀ (m k i)) ∧ ∀ k, u k * τ b = ∑ i, σ₀ (m k i) * u i) : ∃ (π : Space σ₀
    →+ Space τ) (T : Space τ →+ Space σ₀), (∀ a b, T (pair τ a b) = ∑ i, pair σ₀ (a * v i) (u i * b)) ∧ ∀ z,
    π (T z) = Fintype.card I • z := by sorry
end CosetTensor
namespace OrderTransfer
variable {M N I : Type} [AddCommGroup M] [AddCommGroup N]
variable (p a : ℕ) [hp : Fact p.Prime]
/-- Elements killed by p in the image of multiplication by p^(a−1). -/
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
theorem finite_layers (h : Finite (layer p a N)) (k : ℕ) : {y : N | (p^k : ℕ) • y = 0 ∧ ∃ x, (p^(a-1) :
    ℕ) • x = y}.Finite := by sorry
omit hp in
theorem detect_infinite [Finite I] (e : ℕ) (u : ℕ → I → N) (hu : ∀ n, (p^e : ℕ) • u n = 0) (hin :
    Function.Injective (fun n => (p^(a-1) : ℕ) • u n)) : Infinite (layer p a N) := by sorry
theorem lift_layer (ha : 0 < a) [Infinite (layer p a N)] : ∃ g : (ℕ →₀ ZMod (p^a)) →+ N,
    Function.Injective g := by sorry
theorem survive [Finite I] (ha : 0 < a) (C l : ℕ) (hl : l ∣ p^C) (f : ((ℕ × ℕ) →₀ ZMod (p^(a+C))) →+ M) (hf :
    Function.Injective f) (T : M →+ (I → N)) (π : (I → N) →+ M) (ht : ∀ x, π (T x) = l • x) : ∃ g :
    (ℕ →₀ ZMod (p^a)) →+ N, Function.Injective g := by sorry
omit hp in
theorem index_bound (b d : ℕ) (q : (Fin (6*d) → ZMod (p^(b+2))) →+ M) (hq : Function.Surjective q) :
    Nat.card M ∣ p^(6*d*(b+2)) := by sorry
end OrderTransfer
namespace GeneratorAction
/-- Initial exponent for the principal unit. -/ def shift (p : ℕ) := if p = 2 then 2 else 1
/-- Unit defining the action. -/ def step (p : ℕ) := 1 + p ^ shift p
variable (p : ℕ) [hp : Fact p.Prime]
theorem order (b n : ℕ) : 1 ≡ step p ^ n [MOD p ^ (shift p + b)] ↔ p^b ∣ n := by sorry
theorem residues (b : ℕ) : ∃ e : Equiv.Perm (Fin (p^b)), ∀ i, step p ^ i.val ≡ 1 + p^(shift p) * (e i).val
    [MOD p^(shift p+b)] := by sorry
variable {K : Type} [Field K]
theorem orthogonal (b : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ (p^(shift p+b))) (i t : Fin (p^b)) : (∑ j :
    Fin (p^b), (ζ^t.val / ζ^i.val) ^ (step p ^ j.val)) = if t = i then ((p^b : ℕ) : K) else 0 := by sorry
/-- Sum of geometric sums in the cyclotomic calculation. -/
def polynomial (m : ℕ) (z : K) := ∑ j ∈ Finset.range p, ∑ t ∈ Finset.range (j*m), z^t
theorem clear_factor (m : ℕ) (z : K) (h : IsPrimitiveRoot (z^m) p) : polynomial p m z * (1-z) = (p:K)
    := by sorry
theorem recover_word (m : ℕ) (z v : K) (h : IsPrimitiveRoot (z^m) p) : -(polynomial p m z * polynomial p m
    (z ^ step p)) * ((z-1)*(1-z ^ step p)*v) = (p:K)^2*v := by sorry
end GeneratorAction
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000
namespace IntegralLines
open LinearMap Module TensorProduct PlaneLines
open scoped TensorProduct
theorem split_kernel {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [Module.Finite R M] [Module.IsTorsionFree R N] (f :
    M →ₗ[R] N) : ∃ r : M →ₗ[R] f.ker, r.comp f.ker.subtype = LinearMap.id := by sorry
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => ℤ_[p]
local notation "K" => ℚ_[p]
/-- Integral plane inside the rational p-adic plane. -/
def inc (p : ℕ) [Fact p.Prime] : (ℤ_[p] × ℤ_[p]) →ₗ[ℤ] (ℚ_[p] × ℚ_[p]) := (algebraMap ℤ_[p]
    ℚ_[p]).toAddMonoidHom.toIntLinearMap.prodMap (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom.toIntLinearMap
/-- One-dimensional subspaces of the p-adic plane. -/
abbrev Lines (p : ℕ) [Fact p.Prime] := {l : Submodule ℚ_[p] (ℚ_[p] × ℚ_[p]) // finrank ℚ_[p] l = 1}
variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
variable (u : M →ₗ[ℤ] (ℤ_[p] × ℤ_[p])) (l : Lines p)
/-- Embedding followed by projection modulo ℓ. -/
def quotientLine : M →ₗ[ℤ] ((K × K) ⧸ l.val) := (l.val.mkQ.restrictScalars ℤ).comp ((inc p).comp u)
/-- Integral preimage of ℓ. -/ abbrev U := (quotientLine u l).ker
/-- Scalar extension of u. -/ abbrev evalPlane := LinearMap.liftBaseChange D u
/-- Kernel of evaluation. -/ abbrev V := (evalPlane u).ker
/-- Inclusion of U after scalar extension. -/ abbrev liftLine := (U u l).subtype.baseChange D
/-- Intersection of the extended U with V. -/
abbrev W : Submodule D (V u) := (liftLine u l).range.comap (V u).subtype
theorem split_W : ∃ r : (V u) →ₗ[D] (W u l), r.comp (W u l).subtype = LinearMap.id := by sorry
omit [Module.Finite ℤ M] [Module.Free ℤ M] in
theorem line_disjoint (hu : Function.Injective u) (m : Lines p) (hne : l ≠ m) : Disjoint (U u l) (U u m)
    := by sorry
theorem pair_bound (hu : Function.Injective u) (m : Lines p) (hne : l ≠ m) : finrank ℤ (U u l) + finrank ℤ
    (U u m) ≤ finrank ℤ M := by sorry
theorem rank_cost (hu : Function.Injective u) (hl : 2 ≤ finrank D (W u l)) : 3 ≤ finrank ℤ (U u l) := by sorry
theorem unique_large (hu : Function.Injective u) (hm : finrank ℤ M ≤ 5) (i j : Lines p) (hij : i ≠ j) (hi :
    2 ≤ finrank D (W u i)) (hj : 2 ≤ finrank D (W u j)) : False := by sorry
section Abstract
variable {B ι : Type} [AddCommGroup B] [Module (PadicInt p) B] [Module.Free (PadicInt p) B] [Module.Finite
    (PadicInt p) B]
theorem one_large (T : ι → Submodule D B) (hh : ∀ i j, i ≠ j → 2 ≤ finrank D (T i) → 2 ≤ finrank D (T j) →
    False) (hs : ∀ i, ∃ r : B →ₗ[D] T i, r.comp (T i).subtype = LinearMap.id) (x : ⋀[D]^2 B) (hx :
    p • x ∈ boundaries T) : x ∈ boundaries T := by sorry
/-- The exterior quotient has zero additive torsion. -/
def NoExterior (T : ι → Submodule D B) : Prop := ∀ z ∈ AddCommGroup.torsion ((⋀[D]^2 B) ⧸ boundaries T), z = 0
theorem free_quotient (T : ι → Submodule D B) (hh : ∀ i j, i ≠ j → 2 ≤ finrank D (T i) → 2 ≤ finrank D (T j) →
    False) (hs : ∀ i, ∃ r : B →ₗ[D] T i, r.comp (T i).subtype = LinearMap.id) : NoExterior T := by sorry
omit [Module.Free (PadicInt p) B] in
theorem torsion_vanish {F E T N : Type} [AddCommGroup F] [AddCommGroup E] [AddCommGroup T] [AddCommGroup N]
    [Module D N] (S : ι → Submodule D B) (data : Data S F E T N) (h : NoExterior S) (x : T) (hx :
    x ∈ AddCommGroup.torsion T) : x = 0 := by sorry
end Abstract
variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
variable (u : M →ₗ[ℤ] (ℤ_[p] × ℤ_[p]))
theorem rank_five_exterior (hu : Function.Injective u) (hm : finrank ℤ M ≤ 5) : NoExterior (B := ↥(V u)) (W u)
    := by sorry
theorem rank_five_with_data {F E T N : Type} [AddCommGroup F] [AddCommGroup E] [AddCommGroup T]
    [AddCommGroup N] [Module D N] (hu : Function.Injective u) (hm : finrank ℤ M ≤ 5) (data :
    Data (V := ↥(V u)) (W u) F E T N) (x : T) (hx : x ∈ AddCommGroup.torsion T) : x = 0 := by sorry
end IntegralLines
namespace AxisWedges
open Module AddCommGroup PairFactors
variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
local notation "D" => PadicInt p
local notation "V" => ((Fin n → D) × (Fin n → D))
local notation "E" => (⋀[D]^2 V)
/-- Ordered indices i < j. -/ abbrev Pairs (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}
local notation "I" => Pairs n
local notation "C" => (I → D)
/-- First basis block. -/ def U (i : Fin n) : V := (Pi.single i 1, 0)
/-- Second basis block. -/ def Z (i : Fin n) : V := (0, Pi.single i 1)
/-- First coordinate. -/ def f (i : Fin n) : V →ₗ[D] D := (LinearMap.proj i).comp (LinearMap.fst D _ _)
/-- Second coordinate. -/ def g (i : Fin n) : V →ₗ[D] D := (LinearMap.proj i).comp (LinearMap.snd D _ _)
/-- The alternating minor of u and v. -/
def minor (u v : V →ₗ[D] D) : E →ₗ[D] D := exteriorPower.alternatingMapLinearEquiv
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![u,v]))
theorem minor_wedge (u v : V →ₗ[D] D) (x y : V) : minor p u v (wedge p x y) = u x * v y - v x * u y
    := by sorry
/-- Horizontal wedge. -/ def hor (q : I) : E := wedge p (U p q.val.1) (U p q.val.2)
/-- Vertical wedge. -/
def vert (a : Fin n → ℕ) (q : I) : E := wedge p ((p:D)^a q.val.1 • Z p q.val.1 - U p q.val.1)
    ((p:D)^a q.val.2 • Z p q.val.2 - U p q.val.2)
/-- Normalized wedge difference. -/
def prim (a : Fin n → ℕ) (q : I) : E :=
  let i := q.val.1
  let j := q.val.2
  let z := primitive p (a i) (a j)
  z.1 • wedge p (Z p i) (Z p j) + z.2.1 • wedge p (Z p i) (U p j) +
    z.2.2 • wedge p (U p i) (Z p j)
/-- Common divisor of a wedge difference. -/
def scale (a : Fin n → ℕ) (q : I) : D := (p:D)^min (a q.val.1) (a q.val.2)
theorem normalize (a : Fin n → ℕ) (q : I) : vert p a q - hor p q = scale p a q • prim p a q := by sorry
/-- Horizontal minor. -/ def first (q : I) : E →ₗ[D] D := minor p (f p q.val.1) (f p q.val.2)
/-- Signed mixed minor reading the primitive coordinate. -/
def mixed (a : Fin n → ℕ) (q : I) : E →ₗ[D] D := if a q.val.1 ≤ a q.val.2 then -minor p (g p q.val.1)
    (f p q.val.2) else -minor p (f p q.val.1) (g p q.val.2)
theorem sep (q r : I) : ¬ (q.val.2 = r.val.1 ∧ q.val.1 = r.val.2) := by sorry
theorem first_hor (q r : I) : first p q (hor p r) = if q = r then 1 else 0 := by sorry
theorem first_prim (a : Fin n → ℕ) (q r : I) : first p q (prim p a r) = 0 := by sorry
theorem mixed_hor (a : Fin n → ℕ) (q r : I) : mixed p a q (hor p r) = 0 := by sorry
theorem mixed_prim (a : Fin n → ℕ) (q r : I) : mixed p a q (prim p a r) = if q = r then 1 else 0 := by sorry
/-- Horizontal relations. -/ def horizontal : C →ₗ[D] E := Fintype.linearCombination D (hor p)
/-- Vertical relations. -/ def vertical (a : Fin n → ℕ) : C →ₗ[D] E := Fintype.linearCombination D (vert p a)
/-- Primitive relations. -/ def lift (a : Fin n → ℕ) : C →ₗ[D] E := Fintype.linearCombination D (prim p a)
/-- Horizontal coordinates. -/ def seeH : E →ₗ[D] C := LinearMap.pi (first p)
/-- Mixed coordinates. -/ def seeV (a : Fin n → ℕ) : E →ₗ[D] C := LinearMap.pi (mixed p a)
/-- Span of both families of relations. -/
def rel (a : Fin n → ℕ) : Submodule D E := Submodule.span D (Set.range (hor p) ∪ Set.range (vert p a))
theorem h_read (x : C) : seeH p (horizontal p x) = x := by sorry
theorem h_zero (a : Fin n → ℕ) (x : C) : seeH p (lift p a x) = 0 := by sorry
theorem v_read (a : Fin n → ℕ) (x : C) : seeV p a (lift p a x) = x := by sorry
theorem v_zero (a : Fin n → ℕ) (x : C) : seeV p a (horizontal p x) = 0 := by sorry
theorem difference (a : Fin n → ℕ) (x : C) : vertical p a x - horizontal p x = lift p a (fun i =>
    scale p a i * x i) := by sorry
theorem span_iff (a : Fin n → ℕ) (z : E) : z ∈ rel p a ↔ ∃ x y : C, horizontal p x + lift p a (fun i =>
    scale p a i * y i) = z := by sorry
/-- Exponent at the first index. -/ def lo (a : Fin n → ℕ) (q : I) := a q.val.1
/-- Exponent at the second index. -/ def hi (a : Fin n → ℕ) (q : I) := a q.val.2
theorem in_rel (a : Fin n → ℕ) (x : C) : lift p a x ∈ rel p a ↔ reduce p (lo a) (hi a) x = 0 := by sorry
theorem project (a : Fin n → ℕ) (z : E) (k : ℕ) (hk : 0 < k) (h : k • z ∈ rel p a) : horizontal p (seeH p z)
    + lift p a (seeV p a z) = z := by sorry
theorem elementary (a : Fin n → ℕ) : Nonempty (((q : I) → ZMod (p ^ min (a q.val.1) (a q.val.2))) ≃+ torsion
    (E ⧸ rel p a)) := by sorry
open PlaneLines
theorem line_eq (v : Fin n → V) : line (Submodule.span D (Set.range v)) = Submodule.span D (Set.range fun q :
    I => wedge p (v q.val.1) (v q.val.2)) := by sorry
/-- Horizontal sublattice. -/ def axisH : Submodule D V := Submodule.span D (Set.range (U p))
/-- Vertical sublattice. -/
def axisV (a : Fin n → ℕ) : Submodule D V := Submodule.span D (Set.range fun i => (p:D)^(a i) • Z p i - U p i)
theorem rel_eq (a : Fin n → ℕ) : rel p a = line (axisH p) ⊔ line (axisV p a) := by sorry
variable {ι : Type}
theorem boundaries_eq (a : Fin n → ℕ) (W : ι → Submodule D V) (i j : ι) (h : W i = axisH p) (v :
    W j = axisV p a) (other : ∀ k, k ≠ i → k ≠ j → finrank D (W k) ≤ 1) : boundaries W = rel p a := by sorry
theorem axes_torsion (a : Fin n → ℕ) : Nonempty (((q : I) → ZMod (p ^ min (a q.val.1) (a q.val.2))) ≃+ torsion
    (E ⧸ (line (axisH p) ⊔ line (axisV p a)))) := by sorry
variable {F G M N : Type} [AddCommGroup F] [AddCommGroup G] [AddCommGroup M] [AddCommGroup N] [Module
    (PadicInt p) N]
theorem formula_with_data (a : Fin n → ℕ) (W : ι → Submodule D V) (i j : ι) (h : W i = axisH p) (v :
    W j = axisV p a) (other : ∀ k, k ≠ i → k ≠ j → finrank D (W k) ≤ 1) (data : Data W F G M N) :
    Nonempty (((ℕ × ℕ) →₀ ((q : I) → ZMod (p ^ min (a q.val.1) (a q.val.2)))) ≃+ torsion M) := by sorry
end AxisWedges
namespace CurveFields
open HahnSeries
variable (p : ℕ) [hp : Fact p.Prime]
variable {k : Type} [Field k] [CharP k p]
local notation "K" => HahnSeries ℤ k
/-- Characteristic inherited from k. -/
local instance laurentChar : CharP K p := CharP.of_ringHom_of_ne_zero C p hp.out.ne_zero
/-- Image of the m-fold Frobenius. -/
def powers (k : Type) [Field k] [CharP k p] (m : ℕ) : Subfield (HahnSeries ℤ k) := (iterateFrobenius
    (HahnSeries ℤ k) p m).fieldRange
theorem mem (x : K) (m : ℕ) : x ∈ powers p k m ↔ ∃ y : K, y ^ (p^m) = x := by sorry
theorem order_eq (x : K) (h : ∀ m : ℕ, x ∈ powers p k m) : x.order = 0 := by sorry
theorem decreasing : Antitone (powers p k) := by sorry
variable [PerfectRing k p]
theorem constant_mem (c : k) (m : ℕ) : C c ∈ powers p k m := by sorry
theorem intersection (x : K) : (∀ m : ℕ, x ∈ powers p k m) ↔ ∃ c : k, x = C c := by sorry
variable (F : Subfield (HahnSeries ℤ k))
/-- Intersection of F with the next Frobenius image. -/
def stage (m : ℕ) : Subfield F := (powers p k (m + 1)).comap F.subtype
/-- Constant series in F. -/
def constants (F : Subfield (HahnSeries ℤ k)) : Subfield F := (C : k →+* K).fieldRange.comap F.subtype
omit [PerfectRing k p] in
theorem antitone : Antitone (stage p F) := by sorry
theorem common (x : F) : (∀ m, x ∈ stage p F m) ↔ x ∈ constants F := by sorry
omit [PerfectRing k p] in
theorem proper_power (h : F) (hh : h.val ∉ powers p k 1) (m : ℕ) : h ^ (p^(m+1)) ∈ stage p F m ∧ ¬ ∃ y : F,
    y ∈ stage p F m ∧ y^p = h^(p^(m+1)) := by sorry
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V]
theorem independent_at (v : ι → V) (h : LinearIndependent (constants F) v) : ∃ m : ℕ,
    LinearIndependent (stage p F m) v := by sorry
open Module
theorem dimension (v : ι → V) (h : LinearIndependent (constants F) v) (d : ℕ) (W : ℕ → Type) [∀ m,
    AddCommGroup (W m)] [∀ m, Module (stage p F m) (W m)] [∀ m, Module.Finite (stage p F m) (W m)] (f : ∀ m,
    W m →ₗ[stage p F m] V) (hd : ∀ m, finrank (stage p F m) (W m) = d) (hr : ∀ m i, v i ∈ (f m).range) (hk :
    ∀ m, ∃ z : W m, z ≠ 0 ∧ f m z = 0) : Fintype.card ι + 1 ≤ d := by sorry
end CurveFields
namespace CurveForms
variable (p : ℕ) [hp : Fact p.Prime]
variable {C : Type} [Field C] [CharP C p] [PerfectRing C p]
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module C V]
theorem extend (v : ι → V) (h : LinearIndependent (⊥ : Subfield C) v) (stable : ∀ c : ι → C, (∑ i,
    (c i)^p • v i) = 0 → (∑ i, c i • v i) = 0) : LinearIndependent C v := by sorry
variable {J K : Type} [Field K] [Algebra C K] [CharP K p]
theorem log_independent (v : ι → V) (h : LinearIndependent (⊥ : Subfield C) v) (eval : J →
    V →ₗ[C] K) (d : J → K →ₗ[C] K) (separates : ∀ z, (∀ j, eval j z = 0) → z = 0) (log_identity : ∀ j i,
    d j (eval j (v i)) = -(eval j (v i)) ^ p) : LinearIndependent C v := by sorry
end CurveForms
namespace LogCoordinates
open Polynomial
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (D : Derivation k K K)
theorem derive_coefficients (Q : K[X]) : ∃ R : K[X], (∀ i, R.coeff i = D (Q.coeff i)) ∧ ∀ a : ℕ,
    R.eval (a:K) = D (Q.eval (a:K)) := by sorry
theorem unit_power (z : K) (hz : z ≠ 0) (a : ℕ) : D (z ^ a) = z ^ a * (a:K) * (D z / z) := by sorry
theorem interpolate (z : K) (hz : z ≠ 0) (n : ℕ) : ∃ Q : K[X], (∀ a : ℕ, (D : K →
    K)^[n+1] (z^a) = z^a * Q.eval (a:K)) ∧ Q.coeff 0 = 0 ∧ Q.coeff 1 = (D : K → K)^[n] (D z / z) ∧
    Q.coeff (n+1) = (D z / z)^(n+1) ∧ ∀ i, n+1 < i → Q.coeff i = 0 := by sorry
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]
theorem linear_term (Q : K[X]) (hu : ∀ i, p < i → Q.coeff i = 0) (he : ∀ a : ℕ, Q.eval (a:K) = 0) :
    Q.coeff 1 = -(Q.coeff p) := by sorry
theorem log_identity (nilp : ∀ t : K, (D : K → K)^[p] t = 0) (z : K) (hz : z ≠ 0) : (D : K →
    K)^[p-1] (D z / z) = - (D z / z)^p := by sorry
variable {J ι V : Type} [Fintype ι] [AddCommGroup V] [Module k V]
variable [CharP k p] [PerfectRing k p]
theorem extend_log_forms (v : ι → V) (h : LinearIndependent (⊥ : Subfield k) v) (z : ι → K) (hz : ∀ i,
    z i ≠ 0) (coord : J → V →ₗ[k] K) (ds : J → Derivation k K K) (separates : ∀ x, (∀ j, coord j x = 0) →
    x = 0) (hn : ∀ j t, (ds j : K → K)^[p] t = 0) (hc : ∀ j i, coord j (v i) = ds j (z i) / z i) :
    LinearIndependent k v := by sorry
end LogCoordinates
end
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 500000
namespace AllOrders
/-- The additive p-adic plane in multiplicative notation. -/
abbrev Plane (p : ℕ) [Fact p.Prime] := Multiplicative (ℤ_[p] × ℤ_[p])
/-- The completed group algebra of the plane. -/
abbrev Complete (p : ℕ) [Fact p.Prime] := ↥(Completed ℤ_[p] (Plane p))
variable {p : ℕ} [hp : Fact p.Prime]
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
/-- The literal algebraic tensor over the subgroup ring. -/
abbrev M (Γ : Subgroup (Plane p)) := Complete p ⊗[MonoidAlgebra ℤ_[p] Γ] Complete p
/-- The commutative tensor product ring. -/
local instance tensorCommRing (Γ : Subgroup (Plane p)) : CommRing (M Γ) :=
  inferInstanceAs (CommRing (Complete p ⊗[MonoidAlgebra ℤ_[p] Γ] Complete p))
end AllOrders
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
namespace PrincipalParts
open IsLocalization.Away MvPowerSeries
variable {R : Type} [CommRing R] (x y : R)
local notation:max "A" r:max => Localization.Away r
/-- Restriction from the x-chart to the overlap. -/
def fromX : A x →ₗ[R] A (x*y) where
  toFun := awayToAwayRight x y
  map_add' := map_add _
  map_smul' r a := by rw [Algebra.smul_def,RingHom.id_apply,Algebra.smul_def,map_mul,awayToAwayRight_eq]
/-- Restriction from the y-chart to the overlap. -/
def fromY : A y →ₗ[R] A (x*y) where
  toFun := awayToAwayLeft y x
  map_add' := map_add _
  map_smul' r a := by rw [Algebra.smul_def,RingHom.id_apply,Algebra.smul_def,map_mul,awayToAwayLeft_eq]
/-- Sum of the two images. -/
def faces : Submodule R (A (x*y)) := (fromX x y).range ⊔ (fromY x y).range
/-- Top Čech quotient. -/ abbrev H := (A (x*y)) ⧸ faces x y
/-- Principal parts at the two coordinate variables. -/
abbrev Plane (B : Type) [CommRing B] := H (X false : MvPowerSeries Bool B) (X true)
/-- The submodule of p^k multiples in the principal parts. -/
def multiples (p k : ℕ) [Fact p.Prime] : Submodule (MvPowerSeries Bool (PadicInt p)) (Plane (PadicInt p)) :=
  ((p^k : ℕ) • (LinearMap.id : Plane (PadicInt p) →ₗ[MvPowerSeries Bool (PadicInt p)] Plane (PadicInt p))).range
end PrincipalParts
namespace PlaneTorsion
open AddCommGroup TensorProduct
/-- Additive torsion with its inherited module structure. -/
def tor (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] : Submodule A M where
  __ := torsion M
  smul_mem' a x hx := by
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion x).mp hx)
    exact (mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [← smul_comm a,he,smul_zero]⟩)
variable {B V U M : Type} [CommRing B] [AddCommGroup V] [Module B V] [AddCommGroup U] [Module B U]
  [AddCommGroup M] [Module (MvPowerSeries Bool B) M]
local notation "S" => MvPowerSeries Bool B
local notation "H" => PrincipalParts.Plane B
/-- Map induced on principal parts by g. -/
def push (g : V →ₗ[B] U) : H ⊗[B] V →ₗ[S] H ⊗[B] U :=
  AlgebraTensorModule.map (LinearMap.id : H →ₗ[S] H) g
/-- The kernel consists precisely of the relations C, and the image is saturated. -/
structure ExactSupport (C : Submodule B V) (ψ : (H ⊗[B] V) →ₗ[S] M) : Prop where
  kernel : ψ.ker = (push C.subtype).range
  saturated : ∀ n : ℕ, 0 < n → ∀ t, n • t ∈ ψ.range → t ∈ ψ.range
/-- A support map with this kernel and saturation. -/
def Supported (C : Submodule B V) (M : Type) [AddCommGroup M] [Module (MvPowerSeries Bool B) M] : Prop :=
  ∃ ψ : (H ⊗[B] V) →ₗ[S] M, ExactSupport C ψ
/-- A cyclic module, zero for k = 0. -/
abbrev Factor (p k : ℕ) [Fact p.Prime] := PadicInt p ⧸ Ideal.span {(p : PadicInt p)^k}
end PlaneTorsion
namespace PlaneLines
variable {p : ℕ} [Fact p.Prime] {X L : Type} [AddCommGroup X] [Module (PadicInt p) X]
/-- Exterior square modulo the sum of the line relations. -/
abbrev exteriorQuotient (s : L → Submodule (PadicInt p) X) := ((⋀[PadicInt p]^2 X) ⧸ boundaries s)
/-- The supported sequence for exterior squares. -/
def Sequence (s : L → Submodule (PadicInt p) X) (M : Type) [AddCommGroup M]
    [Module (MvPowerSeries Bool (PadicInt p)) M] : Prop := PlaneTorsion.Supported (boundaries s) M
end PlaneLines
namespace PlaneDiagonal
open AllOrders IntegralLines PlaneTorsion Module AddCommGroup
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool D
/-- Coordinate axes in x,y order. -/
def coordAxis (p : ℕ) [Fact p.Prime] (i : Bool) : PadicInt p × PadicInt p := if i then (0,1) else (1,0)
variable (Γ : Subgroup (Plane p)) (u : G →ₗ[ℤ] (PadicInt p × PadicInt p))
/-- The actual integral lattice of Γ. -/
abbrev lattice : Submodule ℤ (D × D) := Γ.toAddSubgroup.toIntSubmodule
/-- The exterior quotient for the integral line intersections of u. -/
abbrev invariant := PlaneLines.exteriorQuotient (p:=p) (X:=↥(V u)) (L:=Lines p) (W u)
/-- The support map has precisely the relations from lines. -/
abbrev PlaneSupported (M : Type) [AddCommGroup M] [Module S M] : Prop :=
  PlaneLines.Sequence (p:=p) (X:=↥(V u)) (L:=Lines p) (W u) M
/-- Identification as left modules, using the prescribed S-action. -/
def TorsionFormula (N : Type) [AddCommGroup N] [Module S N] : Prop :=
  Nonempty ((PrincipalParts.Plane D ⊗[D] tor D (invariant u)) ≃ₗ[S] tor S N)
/-- A direct sum of copies of the finite invariant. -/
def ArrayFormula (N : Type) [AddCommGroup N] : Prop :=
  Nonempty (((ℕ × ℕ) →₀ ↥(torsion (invariant u))) ≃+ ↥(torsion N))
local notation "j" => Submodule.subtype (lattice Γ)
theorem supported_tensor (hg : Γ.FG) (hd : Dense (Γ : Set (Plane p))) :
    finrank D (V j) + 2 = finrank ℤ (lattice Γ) ∧
    ∃ (f : (D × D) ≃ₗ[D] (D × D)) (e : S ≃ₐ[D] Complete p) (L : S →+* M Γ),
      (∀ i, e (1 + MvPowerSeries.X i) = groupElement D (Multiplicative.ofAdd (f (coordAxis p i)))) ∧
      (∀ a, L a = e a ⊗ₜ[MonoidAlgebra D Γ] 1) ∧
      let _ := RingHom.toAlgebra (R := S) («S» := M Γ) L
      PlaneSupported j (M Γ) ∧ TorsionFormula j (M Γ) := by sorry
theorem plane_classification (hg : Γ.FG) (hd : Dense (Γ : Set (Plane p))) :
    ArrayFormula j (M Γ) ∧ Finite ↥(torsion (invariant j)) ∧
    (∃ a : ℕ, ∀ x ∈ torsion (M Γ), (p^a : ℕ) • x = 0) ∧
    (IsAddTorsionFree (M Γ) ∨ Infinite ↥(torsion (M Γ))) := by sorry
theorem rank_five (hg : Γ.FG) (hd : Dense (Γ : Set (Plane p)))
    (hm : finrank ℤ (lattice Γ) ≤ 5) : IsAddTorsionFree (M Γ) := by sorry
theorem five_generators (hd : Dense (Γ : Set (Plane p))) (s : Finset (Plane p))
    (hs : s.card ≤ 5) (h : Subgroup.closure (s : Set (Plane p)) = Γ) : IsAddTorsionFree (M Γ) := by sorry
/-- Image of the word lattice in the plane. -/
def subgroup : Subgroup (Plane p) := (AddMonoidHom.toMultiplicative u.toAddMonoidHom).range
end PlaneDiagonal
namespace GroupRingTorsionClaim
open PlaneDiagonal AddCommGroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [hp : Fact p.Prime] (Γ : Subgroup G)
local notation "D" => PadicInt p
attribute [local instance 2000] subalgebraAdd
theorem dimension_one [T1Space G] (hg : Γ.FG) (hd : Dense (Γ : Set G))
    (h : Finite G ∨ ∃ U : Subgroup G, IsOpen (U : Set G) ∧ Nonempty (U ≃ₜ* Multiplicative D)) :
    IsAddTorsionFree (BalancedTensor D Γ) := by sorry
theorem dimension_two (U : Subgroup G) (hg : Γ.FG) (hd : Dense (Γ : Set G))
    (ho : IsOpen (U : Set G)) (f : U ≃ₜ* AllOrders.Plane p) :
    let Δ := (Γ.comap U.subtype).map f.toMonoidHom
    Nonempty (((G ⧸ U) →₀ ((ℕ × ℕ) →₀ ↥(torsion (invariant (lattice Δ).subtype)))) ≃+
      ↥(torsion (BalancedTensor D Γ))) := by sorry
end GroupRingTorsionClaim
namespace UniformAvoidance
variable {A ι : Type} [CommRing A] (R : Type) [CommRing R] [Algebra R A]
/-- Injectivity on the tensor with M. -/
def Regular (x : A) (M : Type) [AddCommMonoid M] [Module R M] :=
  ∀ z : A ⊗[R] M, x • z = 0 → z = 0
theorem universal [Countable R] [IsNoetherianRing A] (x : ι → A) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    ∃ E : Set ι, E.Countable ∧ ∀ i ∉ E, ∀ (M : Type) [AddCommGroup M] [Module R M], Regular R (x i) M := by sorry
end UniformAvoidance
namespace CurveDescent
/-- Field element underlying a multiplicative character value. -/
def value {F : Type} [Field F] (y : Additive Fˣ) : F := y.toMul.val
variable {p : ℕ} [hp : Fact p.Prime] {k H J : Type} [Field k] [CharP k p] [Finite k]
local notation "K" => HahnSeries ℤ k
theorem formal_curve [Algebra (ZMod p) K] [AddCommGroup H] [Module (PadicInt p) H]
    [Module.Finite (PadicInt p) H] [Fintype J] (φ : H →+ Additive Kˣ) (hφ : Function.Injective φ)
    (h : Module.finrank (PadicInt p) H ≤ 2) (x : J → H) (hx : LinearIndependent ℤ x) :
    ↑(Fintype.card J - 1) ≤ Algebra.trdeg (ZMod p)
      (IntermediateField.adjoin (ZMod p) (Set.range (value ∘ φ ∘ x))) := by sorry
end CurveDescent
namespace PowerPlane
open AllOrders PlaneDiagonal PlaneTorsion Module AddCommGroup
variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (a : Fin n → ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool D
local notation "H" => PrincipalParts.Plane D
/-- Independence through degree (n+1)²−1. -/
def Independent (n : ℕ) : Prop := LinearIndependent ℤ (fun i : Fin ((n+1)*(n+1)) => t^i.val)
theorem degree_example (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ∃ (q c : ℕ) (t : PadicInt p), q.Prime ∧ p < q ∧ (n+1)*(n+1) ≤ q ∧
      t^q = (c : PadicInt p) ∧ (minpoly ℚ (algebraMap (PadicInt p) (Padic p) t)).natDegree = q ∧
      Independent t n := by sorry
theorem binary_nine : ∃ t : PadicInt 2, t^9 = 3 ∧ Independent t 2 := by sorry
/-- Horizontal powers. -/ def A (n : ℕ) (i : Fin (n+1)) : D := t^i.val
/-- Vertical powers. -/ def B (n : ℕ) (i : Fin (n+1)) : D := t^((n+1)*i.val)
/-- Two sets of tail indices. -/ abbrev Tail (n : ℕ) := Fin n ⊕ Fin n
/-- The axes and the tails. -/ abbrev Index (n : ℕ) := Bool ⊕ Tail n
/-- Word lattice. -/ abbrev Word (n : ℕ) := Index n → ℤ
/-- Coefficients of the horizontal powers. -/
def r (p : ℕ) (a : Fin n → ℕ) : Word n →ₗ[ℤ] (Fin (n+1) → ℤ) where
  toFun g := Fin.cons (g (.inl false)) (fun i => (p : ℤ)^(a i) * g (.inr (.inl i)) + g (.inr (.inr i)))
  map_add' x y := by funext i; cases i using Fin.cases <;> simp [mul_add]; ring
  map_smul' z x := by funext i; cases i using Fin.cases <;> simp; ring
/-- Coefficients of the vertical powers. -/
def s (n : ℕ) : Word n →ₗ[ℤ] (Fin (n+1) → ℤ) where
  toFun g := Fin.cons (g (.inl true)) (fun j => g (.inr (.inr j)))
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' z x := by funext i; cases i using Fin.cases <;> simp
/-- Evaluation of the word lattice in the plane. -/
def embed : Word n →ₗ[ℤ] (D × D) := ((Fintype.linearCombination ℤ (A t n)).comp (r p a)).prod
    ((Fintype.linearCombination ℤ (B t n)).comp (s n))
/-- Generated subgroup. -/ abbrev group := subgroup (embed t a)
/-- Exponents of the mixed factors. -/
def pairOrder (a : Fin n → ℕ) (i : AxisWedges.Pairs n) : ℕ := min (a i.val.1) (a i.val.2)
/-- Finite coefficient group. -/
abbrev Factors (p : ℕ) (a : Fin n → ℕ) := (q : AxisWedges.Pairs n) → ZMod (p ^ min (a q.val.1) (a q.val.2))
local notation "Γ" => group t a
theorem all_exponents (h : Independent t n) :
    (Γ).FG ∧ Dense (Γ : Set (Plane p)) ∧ Nonempty (Multiplicative (Word n) ≃* Γ) ∧
    finrank ℤ (lattice Γ) = 2 + 2*n ∧ Nonempty (((ℕ × ℕ) →₀ Factors p a) ≃+ torsion (M Γ)) := by sorry
theorem integral_factors (h : Independent t n) :
    Nonempty ((∀ i, Factor p (pairOrder a i)) ≃ₗ[D] tor D (invariant (embed t a))) := by sorry
theorem mixed_tensor (h : Independent t n) :
    ∃ (e : S ≃ₐ[D] Complete p) (L : S →+* M Γ),
      (∀ i, e (1 + MvPowerSeries.X i) = groupElement D (Multiplicative.ofAdd (coordAxis p i))) ∧
      (∀ a, L a = e a ⊗ₜ[MonoidAlgebra D Γ] 1) ∧
      let _ := RingHom.toAlgebra (R := S) («S» := M Γ) L
      Nonempty ((∀ i, H ⧸ PrincipalParts.multiples p (pairOrder a i)) ≃ₗ[S] tor S (M Γ)) := by sorry
theorem explicit_torsion (p : ℕ) [Fact p.Prime] :
    ∃ z : PadicInt p, Independent z 2 ∧ (∃ q c : ℕ, q.Prime ∧ 9 ≤ q ∧ z^q = (c : PadicInt p)) ∧
      ∀ k : ℕ, 0 < k →
        let Δ := PrimeGrid.gamma (p^k) z (-(z^3)) (z^2) (-(z^6))
        Δ.FG ∧ Dense (Δ : Set (Plane p)) ∧ Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Δ) ∧
        finrank ℤ (lattice Δ) = 6 ∧ ∃ f : (ℕ →₀ ZMod (p^k)) ≃+ ↥(torsion (M Δ)),
          ∀ u, u ≠ 0 → ∀ w, (f u).val ≠ (p^k) • w := by sorry
end PowerPlane
end
