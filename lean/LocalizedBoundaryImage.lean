module

public import FiniteImage
public import LocalizedLifting
public import PuncturedStalks

/-!
# Connecting images and stalk decomposition on the localized charts

Transport through the explicit fraction equivalences of the full
two-chart complex. Integrally and modulo every p-power the image is
formed by tensoring the inclusion of the line relations. The formula
uses the image and needs no saturation assumption on those relations.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra SeriesLocal PrincipalParts Module RingBalance DiagonalRegular
open scoped TensorProduct
variable {B D V W J : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]
  [Fintype J] [LinearOrder J]
  {b : Basis J D W} {g : V →ₗ[D] W}
  {f h : MvPowerSeries Bool B} {d : (J → Full B) →ₗ[Full B] Full B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Support
namespace FullComparison

namespace Coordinates
variable (Y : Coordinates b g d f h)
local notation "K" => PlaneKoszul.low d
local notation "N" => H f h ⊗[D] (⋀[D]^2 V)

include Y

/-- The boundary on the two actual charts, with the sign fixed by
Low.chartConnect. Its overlap convention is that of the open complex. -/
def chartDelta : (K).ChartOne (fl f) (fl h) →ₛₗ[(fullMap B).toRingHom] N :=
  Y.output.comp (((K).totalEquiv (fl f) (fl h) T).symm.toLinearMap.comp
    ((K).chartConnect (fl f) (fl h)))

theorem chart_delta_value (z : (K).OpenOne (fl f) (fl h) 0) :
    Y.chartDelta ((K).oneEquiv (fl f) (fl h) z) = Y.delta z := by
  simp only [chartDelta, Low.chartConnect, delta, LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem chart_delta_range :
    Set.range Y.chartDelta = Set.range Y.delta := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨z, rfl⟩ := ((K).oneEquiv (fl f) (fl h)).surjective u
    exact ⟨z, (Y.chart_delta_value z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,Y.chart_delta_value z⟩

end Coordinates
end FullComparison
end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module IntegralLines PlaneAlgebra PlaneTorsion SeriesLocal DiagonalRegular
open RingBalance PlaneKoszul KoszulExterior PrincipalParts PlaneLines
open scoped TensorProduct
attribute [local instance] axesOrder
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "T" => Full D
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (ratio D (letters e) ∘ v)
local notation "x" => (X false : A)
local notation "y" => (X true : A)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 1100000

attribute [local instance] precisionAlgebra
include hb


theorem integral_chart_image (he : Function.Injective e) :
    Set.range (originCoordinates e b hb).chartDelta =
      Set.range (fromRelations (V:=↥(⋀[D]^2 (V e))) x y (lineRelations e)) :=
  (originCoordinates e b hb).chart_delta_range.trans (integral_connecting_image e b hb he)

theorem finite_chart_image (he : Function.Injective e) (a : ℕ) :
    let q := reduceSeries p a
    Set.range (special_coordinates e b hb a).chartDelta =
      Set.range (fromRelations («D»:=D) (V:=↥(⋀[D]^2 (V e))) (q x) (q y) (lineRelations e)) :=
  (special_coordinates e b hb a).chart_delta_range.trans (finite_connecting_image e b hb he a)

theorem chart_forget (z : (low (d)).Total (fl x) (fl y)) :
    forgetSupport e b hb ((originCoordinates e b hb).output
      (((low (d)).totalEquiv (fl x) (fl y) T).symm z)) =
        (low (d)).chartBottom (fl x) (fl y) z :=
  boundary_face e b hb _

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module Support
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
open RingBalance DiagonalRegular SeriesLocal KoszulExterior PlaneKoszul
attribute [local instance] axesOrder
variable {I : Type} [Fintype I] [LinearOrder I] (b : Basis (Bool ⊕ I) ℤ G)
  (he : Function.Injective e) (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "v" => Multiplicative.ofAdd ∘ b

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 720000

variable (a : ℕ)
local notation "B" => ZMod (p^a)
local notation "W" => Full B
local notation "ρ" => PadicInt.toZModPow (p:=p) a
local notation "λ₀" => lft B (MvPowerSeries Bool B)
local notation "j" => RingHom.comp (λ₀) (MvPowerSeries.map (σ:=Bool) (ρ))
local notation "η" => ratio B (changeLetters e ρ) ∘ v
local notation "Σ₀" => linePoints e
local notation "C" => low (form (η))

/-- Punctured-plane homology on the localized charts, in stalk coordinates. -/
def chart_stalks :
    (C).ChartOne ((j) (X false)) ((j) (X true)) ≃ₗ[W]
      Π₀ l : Met e, (Σ₀).Stalk (j) (C).First (indexPoints e l) :=
  ((C).oneEquiv ((j) (X false)) ((j) (X true))).symm.trans
    (line_decomposition e b he hb a)

include he hb in
theorem chart_stalk_restriction (z : (C).First) (l : Met e) :
    chart_stalks e b he hb a ((C).chartFirst ((j) (X false)) ((j) (X true)) z) l =
      (Σ₀).germ (j) (C).First (point e l) z := by
  let u := (C).oneEquiv ((j) (X false)) ((j) (X true))
  have h := congrArg (line_decomposition e b he hb a) (u.symm_apply_apply
    ((C).restrictOne ((j) (X false)) ((j) (X true)) z))
  exact (DFunLike.congr_fun h l).trans (line_restriction e b he hb a z l)

end PlaneDiagonal
end
