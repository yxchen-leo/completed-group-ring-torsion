module

public import LatticeChange
public import VariableChange

/-!
Supported comparison for the original tensor of the completed group
algebra over the discrete subgroup ring, with no homological hypotheses.
The formula uses the left action in axes supplied by density.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open AllOrders PlaneAlgebra PlaneLines PlaneTorsion IntegralLines Module
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
  (Γ : Subgroup (Plane p)) (u : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (f : (PadicInt p × PadicInt p) ≃ₗ[PadicInt p] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 300000

theorem PlaneSupported.formula' {N : Type} [AddCommGroup N] [Module A N]
    (h : PlaneSupported u N) : TorsionFormula u N := by
  unfold PlaneSupported at h
  unfold TorsionFormula invariant
  exact @PlaneLines.Sequence.torsion p hp ↥(V u) (Lines p) (V u).addCommGroup (V u).module N _ _ (W u) h

/-- Exactness and saturation for the actual balanced tensor in frame f. -/
def PlaneSequence : Prop :=
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ (variablesOf f))
  PlaneSupported u (M Γ)

/-- The torsion isomorphism over the *left* completed group algebra,
using the Iwasawa variables given by the columns of f. -/
def PlaneFormula : Prop :=
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ (variablesOf f))
  TorsionFormula u (M Γ)

theorem PlaneSequence.formula (h : PlaneSequence Γ u f) : PlaneFormula Γ u f := by
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ (variablesOf f))
  unfold PlaneSequence at h
  unfold PlaneFormula
  dsimp only at h ⊢
  exact PlaneSupported.formula' u h

theorem PlaneSupported.move {N T : Type} [AddCommGroup N] [Module A N] [AddCommGroup T] [Module A T]
    (g : N ≃ₗ[A] T) (h : PlaneSupported u N) : PlaneSupported u T := by
  unfold PlaneSupported at h ⊢
  exact PlaneLines.Sequence.move h g

theorem supported_in_frame {I : Type} [Fintype I] [LinearOrder I]
    (b : Basis (Bool ⊕ I) ℤ G) (hu : Function.Injective u) (hc : Covers u Γ)
    (h : ∀ i, u (b (.inl i)) = f (coordAxis p i)) :
    PlaneSequence Γ u f := by
  let e := normalize u f
  have he := normal_injective u f hu
  have hb (i : Bool) : e (b (.inl i)) = coordAxis p i :=
    f.injective ((normalize_apply u f _).trans (h i))
  have hq := represents_subgroup u f Γ hc
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ (variablesOf f))
  have hg := linear_presentation Γ e b (variablesOf f) hq hb
  dsimp only [tailLetters] at hg
  let g := Classical.choice hg
  have hs := model_support e b he hb
  have hx := PlaneSupported.move e g.symm hs
  have ht := support_change u e f.symm (N := M Γ) (fun _ => rfl) hx
  unfold PlaneSequence
  exact ht

variable [Module.Finite ℤ G] [Module.Free ℤ G]

/-- Comparison for any finite free presentation of a dense subgroup.
The support map has exactly the exterior relations and saturated image. -/
theorem general_comparison (hu : Function.Injective u) (hc : Covers u Γ) (hd : DenseRange u) :
    finrank D (V u) + 2 = finrank ℤ G ∧
    ∃ f : (D × D) ≃ₗ[D] (D × D), PlaneSequence Γ u f ∧ PlaneFormula Γ u f := by
  obtain ⟨I,t,o,b,f,hf⟩ := dense_axes u hd
  let e := normalize u f
  have hb (i : Bool) : e (b (.inl i)) = coordAxis p i :=
    f.injective ((normalize_apply u f _).trans (hf i))
  have hs := supported_in_frame Γ u f b hu hc hf
  refine ⟨?_,f,hs,PlaneSequence.formula Γ u f hs⟩
  rw [kernel_change u e f.symm (fun _ => rfl)]
  exact rank_kernel e b hb

end PlaneDiagonal
end
