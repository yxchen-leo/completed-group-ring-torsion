module

public import FullComparison
public import ReadLiftedBasis
public import ExteriorIsomorphism

/-!
Transfer the full supported comparison to any other integral basis.
The image is measured by the same inclusion into the integral lattice.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra KoszulExterior SeriesLocal DiagonalRegular RingBalance
open scoped TensorProduct
variable {G I J B D U : Type} [CommRing B] [AddCommGroup G] [Fintype I] [Fintype J]
  (b : Basis J ℤ G) (c : Basis I ℤ G) (χ : Multiplicative G →* MvPowerSeries Bool B)
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
local notation "d" => SeriesLocal.diff B χ
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

open Algebra.TensorProduct in
theorem lift_change :
    ∃ φ : (I → T) ≃ₗ[T] (J → T), (∀ v, form (d ∘ c) v = form (d ∘ b) (φ v)) ∧
      ∀ i, (vectors (fullMap B).toRingHom).map (φ (Pi.basisFun T I i)) = coords b S (c i) := by
  have ha (x y : G) : d (x+y) = d x + (d x + 1) * d y := by
    have he : d (x+y) + 1 = (d x + 1) * (d y + 1) := by
      simp only [SeriesLocal.diff,ratio,sub_add_cancel,tmul_mul_tmul]
      rw [← map_mul χ,← map_mul χ,← mul_inv]
      rfl
    linear_combination he
  obtain ⟨φ,hφ,hh⟩ := marked_equiv b d (fullMap B).toRingHom
    (by simp [SeriesLocal.diff,ratio,Algebra.TensorProduct.one_def]) ha
    (fun x => diag_ratio χ (Multiplicative.ofAdd x)) c
  exact ⟨φ,fun v => (LinearMap.congr_fun hφ v).symm,hh⟩

variable [CommRing D] [Algebra D (MvPowerSeries Bool B)] [AddCommGroup U] [Module D U]
  [LinearOrder I] [LinearOrder J] (g : U →ₗ[D] (D ⊗[ℤ] G)) {x y : MvPowerSeries Bool B}

theorem transport_full (n : ℕ) (h : FullComparison (b.baseChange D) g (form (d ∘ b)) x y n) :
    FullComparison (c.baseChange D) g (form (d ∘ c)) x y n := by
  obtain ⟨φ,hφ,hh⟩ := lift_change b c χ
  obtain ⟨j,hj,hr,he⟩ := h
  let F := windowIso φ hφ n
  let m := F.onSupport (fl x) (fl y) S
  refine ⟨j.comp m.toLinearMap,hj.comp m.injective,?_,?_⟩
  · exact (LinearMap.range_comp_of_range_eq_top j
      (LinearMap.range_eq_top.mpr m.surjective)).trans hr
  intro k z
  change j (F.onSupport (fl x) (fl y) S _) = _
  rw [Support.Low.Iso.onSupport_mk,he]
  exact read_lifted D b c φ.toLinearMap hh n z.val.2.2.2

end PlaneDiagonal
end
