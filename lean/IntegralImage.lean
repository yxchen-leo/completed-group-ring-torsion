module

public import BoundaryReduction
public import FullSupportRow

/-!
The integral connecting homomorphism in the full support row has
exactly the image of the sum of the line squares. Its complementary
map is the original face into the unshortened tensor quotient.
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


local notation "K" => low (d)
abbrev lineRelations := boundaries (V:=↥(V e)) (W e)

include hb in
theorem originCoordinates : FullComparison.Coordinates (V:=↥(V e)) (W:=D ⊗[ℤ] G) (b.baseChange D) (V e).subtype d x y :=
  (origin_full e b hb 2).coordinates (lattice_split e b hb) pair_origin

include hb

theorem boundary_face (z : (K).LocalHomology (fl x) (fl y)) :
    forgetSupport e b hb ((originCoordinates e b hb).output z) = (K).bottom (fl x) (fl y) z := by
  let h₁ := (K).representative (fl x) (fl y) T z
  let i := h₁.choose
  let w := h₁.choose_spec.choose
  have hw := h₁.choose_spec.choose_spec
  have hi := (lattice_split e b hb)
  have hz := (originCoordinates e b hb).apply_at i w
  have hu := (origin_full e b hb 2).on_class hi i (encode d _ _ w)
  have hh := onExterior_inj (V:=↥(V e)) (W:=D ⊗[ℤ] G) x y 2 (V e).subtype hi.choose hi.choose_spec
  have H : (originCoordinates e b hb).output z = atOrigin e b hb i w :=
    (congrArg (originCoordinates e b hb).output hw.symm).trans (hh (hz.trans hu.symm))
  have ht := ((K).bottom_local (fl x) (fl y) i (Submodule.Quotient.mk w)).symm
  exact (congrArg (forgetSupport e b hb) H).trans
    ((forget_value e b hb i w).trans (ht.trans (congrArg ((K).bottom (fl x) (fl y)) hw)))

theorem integral_connecting_image (he : Function.Injective e) :
    Set.range (originCoordinates e b hb).delta =
      Set.range (fromRelations (V:=↥(⋀[D]^2 (V e))) x y (lineRelations e)) := by
  let Z := originCoordinates e b hb
  let C := lineRelations e
  let τ := fromRelations (V:=↥(⋀[D]^2 (V e))) x y C
  have hj : Set.range Z.delta = Set.range (Z.output ∘ (K).connect (fl x) (fl y)) := rfl
  rw [hj]
  refine (K).connect_range (fl x) (fl y) Z.output Z.bijection.2 τ ?_
  intro z
  have h := (forget_exact e b hb he).kernel
  have hu : Z.output z ∈ (forgetSupport e b hb).ker ↔
      forgetSupport e b hb (Z.output z) = 0 := LinearMap.mem_ker
  rw [h] at hu
  have h₀ := boundary_face e b hb z
  exact hu.trans ⟨fun hy => h₀.symm.trans hy, fun hy => h₀.trans hy⟩

end PlaneDiagonal
end
