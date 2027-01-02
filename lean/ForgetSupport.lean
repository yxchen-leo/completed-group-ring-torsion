module

public import OriginComparison
public import AugmentedFace

/-!
Forgetting support, in the actual full presentation. The map
takes an augmented cycle to its constant term. Its kernel consists
of line wedges, its image is saturated and its image is precisely
the kernel of punctured restriction.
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

include hb


theorem origin_value (k : ℕ) (z : (low d).cycles (fl x ^ k) (fl y ^ k)) :
    sectionMap e b hb (atOrigin e b hb k z) = (δ).range.mkQ (project D z.val.1) := by
  have h := congrArg (psi (tail_diagonal e b)) (origin_symbol e b hb k z)
  have ht := symbol_face (letters e) v (standard_letters e b hb) (tail_diagonal e b) k z
  exact h.trans ht

def forgetSupport : N →ₗ[A] (T ⧸ (d).range) :=
  (ordinary (letters e) v (standard_letters e b hb)).symm.toLinearMap.comp (sectionMap e b hb)

theorem forget_value (k : ℕ) (z : (low d).cycles (fl x ^ k) (fl y ^ k)) :
    forgetSupport e b hb (atOrigin e b hb k z) = (d).range.mkQ z.val.1 := by
  let j := ordinary (letters e) v (standard_letters e b hb)
  have h := (origin_value e b hb k z).trans
    (ordinary_mk (letters e) v (standard_letters e b hb) z.val.1).symm
  exact (congrArg j.symm h).trans (j.symm_apply_apply _)

theorem forget_exact (he : Function.Injective e) :
    ExactSupport (boundaries (V:=↥(V e)) (W e)) (forgetSupport e b hb) := by
  have hh := (section_exact e b hb he).post
    (ordinary (letters e) v (standard_letters e b hb)).symm
  exact hh

theorem restriction_exact (z : T ⧸ (d).range) :
    (low d).openRestriction (fl x) (fl y) z = 0 ↔ z ∈ (forgetSupport e b hb).range :=
  (low d).restriction_image _ _ (atOrigin e b hb) (forgetSupport e b hb)
    (forget_value e b hb) (origin_onto e b hb) z

end PlaneDiagonal
end
