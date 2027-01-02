module

public import IntegralImage

/-!
The line-image formula at each precision on the full reduced tensor.
It describes the image of tensoring the inclusion of the integral line
sum, so it also covers nonsaturated sums and their possible kernels.
-/

@[expose] public section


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
local notation "E" => Both Bool D
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (ratio D (letters e) ∘ v)
local notation "δ" => form (tailRel D (letters e) v)
local notation "x" => (X false : A)
local notation "y" => (X true : A)
local notation "fl" => lft D A
local notation "N" => PrincipalParts.Plane D ⊗[D] (⋀[D]^2 (V e))
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 1100000


attribute [local instance] precisionAlgebra
include hb

theorem special_coordinates (a : ℕ) :
    let B := ZMod (p^a)
    let ρ := PadicInt.toZModPow (p:=p) a
    let q := reduceSeries p a
    FullComparison.Coordinates (V:=↥(V e)) (W:=D ⊗[ℤ] G) (b.baseChange D) (V e).subtype
      (form (ratio B (changeLetters e ρ) ∘ v)) (q x) (q y) := by
  have hn : area (coordAxis p false) (coordAxis p true) ≠ 0 := by simp [area,coordAxis]
  have h₀ := (finite_full e b hb hn a 2).coordinates (lattice_split e b hb) (prime_power_pair hn a)
  rw [axis_parameter,axis_parameter] at h₀
  exact h₀

theorem finite_connecting_image (he : Function.Injective e) (a : ℕ) :
    let q := reduceSeries p a
    Set.range (special_coordinates e b hb a).delta =
      Set.range (fromRelations («D»:=D) (V:=↥(⋀[D]^2 (V e))) (q x) (q y) (lineRelations e)) := by
  let B := ZMod (p^a)
  let q := reduceSeries p a
  let ρ := PadicInt.toZModPow (p:=p) a
  let g := form (ratio B (changeLetters e ρ) ∘ v)
  let h := punctured_surjection e b he hb a
  let r := h.choose
  have hs := h.choose_spec
  have hr : OpenSurjection d g (fl x) (fl y) (lft B (MvPowerSeries Bool B) (q x))
      (lft B (MvPowerSeries Bool B) (q y)) r := by
    change OpenSurjection d g (fl x) (fl y) (lft B (MvPowerSeries Bool B) (MvPowerSeries.map ρ x))
      (lft B (MvPowerSeries Bool B) (MvPowerSeries.map ρ y)) r
    rw [map_X,map_X]
    exact hs.2
  have ht := FullComparison.Coordinates.image q r hs.1.diagonal (originCoordinates e b hb)
    (special_coordinates e b hb a) (lattice_split e b hb) hr (lineRelations e)
    (reduceSeries_onto p a) (integral_connecting_image e b hb he)
  exact ht

end PlaneDiagonal
end
