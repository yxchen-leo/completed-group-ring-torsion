module

public import DenseAxes
public import CoordinatePresentation

/-!
The completed group algebra is functorial under an integral linear
change of frame. Relate the normalized characters to the original subgroup.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra AllOrders CompletedMaps

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
  (u : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (f : (PadicInt p × PadicInt p) ≃ₗ[PadicInt p] (PadicInt p × PadicInt p))

local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)

def groupFrame : Plane p →* Plane p := AddMonoidHom.toMultiplicative f.toLinearMap.toAddMonoidHom

theorem cont_frame : Continuous (groupFrame f) := continuous_frame f

theorem opposite : Function.LeftInverse (groupFrame f.symm) (groupFrame f) :=
  fun x => congrArg Multiplicative.ofAdd (f.symm_apply_apply x.toAdd)

def pushFrame : Complete p ≃ₐ[D] Complete p :=
  AlgEquiv.ofAlgHom (push D _ (cont_frame f)) (push D _ (cont_frame f.symm))
    (AlgHom.ext (push_split _ (cont_frame f.symm) _ (cont_frame f) (opposite f.symm)))
    (AlgHom.ext (push_split _ (cont_frame f) _ (cont_frame f.symm) (opposite f)))

def variablesOf : A ≃ₐ[D] A :=
  ((iwasawa p).symm.trans (pushFrame f)).trans (iwasawa p)

theorem variables_char (x : D × D) :
    variablesOf f (char (.ofAdd x)) = char (.ofAdd (f x)) := by
  change (iwasawa p) (pushFrame f ((iwasawa p).symm (iwasawa p _))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg (iwasawa p) (push_element (R := D) _ (cont_frame f) (.ofAdd x))

def normalize : G →ₗ[ℤ] (D × D) := (f.symm.toLinearMap.restrictScalars ℤ).comp u

@[simp] theorem normalize_apply (x : G) : f (normalize u f x) = u x :=
  f.apply_symm_apply _

theorem normal_injective (hu : Function.Injective u) : Function.Injective (normalize u f) :=
  f.symm.injective.comp hu

def Covers (Γ : Subgroup (Plane p)) : Prop :=
  ∀ y : Plane p, y ∈ Γ ↔ ∃ g : G, u g = y.toAdd

theorem normalized_letters (x : G) :
    variablesOf f (letters (normalize u f) (.ofAdd x)) = char (.ofAdd (u x)) := by
  change variablesOf f (char (.ofAdd (normalize u f x))) = _
  rw [variables_char,normalize_apply]

theorem represents_subgroup (Γ : Subgroup (Plane p)) (hc : Covers u Γ) :
    Represents Γ (normalize u f) (variablesOf f) := by
  constructor
  · intro g
    rw [normalized_letters]
    exact char_in Γ ((hc _).mpr ⟨g,rfl⟩)
  intro y hy
  obtain ⟨g,hg⟩ := (hc y).mp hy
  exact ⟨g,by rw [normalized_letters,hg]; rfl⟩

end PlaneDiagonal
end
