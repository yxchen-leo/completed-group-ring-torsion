module

public import SupportedPlane
public import LineGenerator

/-!
Independence of the exterior relations under an integral change of
frame. It suffices to move the integral intersection of each line into
a line in each direction, even for lines disjoint from the lattice.
-/

@[expose] public section

noncomputable section
namespace PlaneLines
open PlaneTorsion
variable {p : ℕ} [Fact p.Prime] {X Y L J : Type} [AddCommGroup X] [Module (PadicInt p) X]
    [AddCommGroup Y] [Module (PadicInt p) Y]
local notation "R" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)

theorem sequence_change {M : Type} [AddCommGroup M] [Module A M]
    (f : X ≃ₗ[R] Y) (s : L → Submodule R X) (t : J → Submodule R Y)
    (h : ∀ l, ∃ j, ∀ x ∈ s l, f x ∈ t j)
    (h' : ∀ j, ∃ l, ∀ y ∈ t j, f.symm y ∈ s l)
    (hc : Sequence t M) : Sequence s M := by
  refine Supported.transfer (C := boundaries s) (T := boundaries t) hc (square f) ?_
    (LinearEquiv.refl A M)
  refine le_antisymm (move_lines f _ _ h) ?_
  intro y hy
  refine ⟨square f.symm y,move_lines f.symm t s h' ⟨y,hy,rfl⟩,?_⟩
  change exteriorPower.map 2 f.toLinearMap (exteriorPower.map 2 f.symm.toLinearMap y) = y
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,
    show f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id from
      LinearMap.ext f.apply_symm_apply,exteriorPower.map_id,LinearMap.id_apply]

end PlaneLines
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (u e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (f : (PadicInt p × PadicInt p) ≃ₗ[PadicInt p] (PadicInt p × PadicInt p))

local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)

theorem kernel_change (h : ∀ g, f (u g) = e g) : V u = V e := by
  have he (x : D ⊗[ℤ] G) : f (evalPlane u x) = evalPlane e x := by
    induction x using TensorProduct.inductionOn with
    | tmul a g => rw [evalPlane,LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul,map_smul,h]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  ext x
  change (evalPlane u x = 0) ↔ evalPlane e x = 0
  rw [← he,map_eq_zero_iff _ f.injective]

theorem U_change (h : ∀ g, f (u g) = e g) (l : Lines p) :
    ∃ j, U u l ≤ U e j := by
  by_cases hz : ∃ x : U u l, u x.val ≠ 0
  · obtain ⟨a,ha,hu⟩ := integral_generator u l hz
    have hn : e a.val ≠ 0 := by rw [← h]; exact (map_ne_zero_iff _ f.injective).mpr ha
    refine ⟨generated _ hn,fun x hx => (on_line e _ x).mpr ?_⟩
    obtain ⟨s,hs⟩ := hu ⟨x,hx⟩
    rw [← h x,show u x = _ from hs,map_smul,h,inc_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  push Not at hz
  refine ⟨l,fun x hx => (on_line e _ x).mpr ?_⟩
  rw [← h,show u x = 0 from hz ⟨x,hx⟩,map_zero,map_zero]
  exact l.val.zero_mem

theorem W_change (h : ∀ g, f (u g) = e g) (q : (V u) ≃ₗ[D] (V e))
    (hq : ∀ z, (q z).val = z.val) (l : Lines p) :
    ∃ j, ∀ x ∈ W u l, q x ∈ W e j := by
  obtain ⟨j,hj⟩ := U_change u e f h l
  refine ⟨j,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ : ∃ y, liftLine u l y = x.val := hx
  refine ⟨(Submodule.inclusion hj).baseChange D y,?_⟩
  change (liftLine e j) _ = (q x).val
  rw [hq,← hy,← LinearMap.comp_apply]
  simp only [liftLine,← LinearMap.baseChange_comp]
  rfl

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
theorem support_change {N : Type} [AddCommGroup N] [Module A N] (h : ∀ g, f (u g) = e g)
    (hc : PlaneSupported e N) : PlaneSupported u N := by
  let q := LinearEquiv.ofEq _ _ (kernel_change u e f h)
  have h' (x : G) : f.symm (e x) = u x := by rw [← h,f.symm_apply_apply]
  have hq := PlaneLines.sequence_change (p := p) (X := ↥(V u)) (Y := ↥(V e)) q (W u) (W e)
    (W_change u e f h q (fun _ => rfl)) (W_change e u f.symm h' q.symm (fun _ => rfl)) hc
  exact hq

end PlaneDiagonal
end
