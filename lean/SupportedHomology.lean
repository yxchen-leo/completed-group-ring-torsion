module

public import AllPresentations
public import LocalizedNaturality

/-!
# Supported homology of the full balancing complex

With n the exterior degree, the total homological degree is n−2.
The reference basis b sets the two coordinate axes. The complex uses
an independent choice of basis c, and the two supports can be any
pair of directions with nonzero determinant over the fraction field.
LocalizedNaturality gives the reduction and enlargement squares for
the equivalence used here.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra SeriesLocal PrincipalParts Module RingBalance DiagonalRegular
open scoped TensorProduct
variable {B D V W J : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]
  [Fintype J] [LinearOrder J]
  (b : Basis J D W) (g : V →ₗ[D] W)
  (d : (J → Full B) →ₗ[Full B] Full B) (f h : MvPowerSeries Bool B) (n : ℕ)
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
local notation "K" => window d n
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 640000
open Support

/-- Comparison in total degree n−2. The cycles and boundaries are those of
the augmented localized complex. The last condition gives the map on every
representative, including every choice of denominator on the overlap. -/
def SupportedHomology : Prop :=
  (K).totalCycles (fl f) (fl h) =
    (Charts.differential (fl f) (fl h) (below d n) (again d n) (lower d n)).ker ∧
  ((K).totalBounds (fl f) (fl h)).map ((K).totalCycles (fl f) (fl h)).subtype =
    (Charts.differential (fl f) (fl h) (again d n) (lower d n) (boundary d n)).range ∧
  Function.Injective (onExterior f h n g) ∧
  ∃ j : (K).Total (fl f) (fl h) ≃ₗ[S] H f h ⊗[D] (⋀[D]^n V),
    ∀ (z : (K).totalCycles (fl f) (fl h)) (k : ℕ) (w : ⋀[T]^n (J → T)),
      z.val.2.2.2 = Charts.frac (fl f * fl h) k w →
        onExterior f h n g (j (Submodule.Quotient.mk z)) =
          readTop f h (fullMap B) (b.exteriorPower n)
            ((Pi.basisFun T J).exteriorPower n) k w

theorem FullComparison.localized [IsNoetherianRing B] (hp : SupportPair f h)
    (hg : ∃ u : W →ₗ[D] V, u.comp g = LinearMap.id)
    (F : FullComparison b g d f h n) : SupportedHomology b g d f h n := by
  obtain ⟨u, hu⟩ := hg
  exact ⟨total_cycles hp d n, total_range d _ _ n, onExterior_inj f h n g u hu,
    F.totalIdentify ⟨u,hu⟩, F.total_overlap ⟨u,hu⟩⟩

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra IntegralLines SeriesLocal DiagonalRegular MvPowerSeries
open scoped TensorProduct
attribute [local instance] precisionAlgebra axesOrder

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
  {J : Type} [Fintype J] [LinearOrder J] (c : Basis J ℤ G)
  {x y : PadicInt p × PadicInt p}
local notation "D" => PadicInt p
local notation "L" => D ⊗[ℤ] G
local notation "v" => (Multiplicative.ofAdd ∘ c)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 560000

attribute [local irreducible] FullComparison SupportedHomology

include hb in
/-- The support lemma with integral coefficients and arbitrary Koszul basis. -/
theorem integral_supported_homology (hne : area x y ≠ 0) (n : ℕ) :
    SupportedHomology (V:=↥(V e)) (W:=L) (c.baseChange D) (V e).subtype
      (form (ratio D (letters e) ∘ v)) (direction x) (direction y) n :=
  FullComparison.localized _ _ _ _ _ _ (character_pair hne) (lattice_split e b hb)
    (integral_full_basis e b hb c hne n)

include hb in
/-- The same identification over the coefficient ring modulo p^a. -/
theorem finite_supported_homology (hne : area x y ≠ 0) (a n : ℕ) :
    let ρ := PadicInt.toZModPow (p:=p) a
    SupportedHomology (V:=↥(V e)) (W:=L) (c.baseChange D) (V e).subtype
      (form (ratio (ZMod (p^a)) (changeLetters e ρ) ∘ v))
      (MvPowerSeries.map ρ (direction x)) (MvPowerSeries.map ρ (direction y)) n := by
  exact FullComparison.localized _ _ _ _ _ _ (prime_power_pair hne a)
    (lattice_split e b hb) (finite_full_basis e b hb c hne a n)

end PlaneDiagonal
end
