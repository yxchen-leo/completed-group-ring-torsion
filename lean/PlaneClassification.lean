module

public import FiniteInvariant
public import PlaneTheorem

/-!
Uniform exponent and the finite additive invariant for each dense
finitely generated subgroup. Nonzero torsion is necessarily infinite.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion
open Module AddCommGroup
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [AddCommGroup E] [Module (PadicInt p) E]
  [Module.Finite (PadicInt p) E] {M : Type} [AddCommGroup M]
local notation "D" => PadicInt p

/-- The countable sum is uniformly killed by a power of p, even without
any finiteness hypothesis on the module that contains it. -/
theorem classify (h : Nonempty (((ℕ × ℕ) →₀ ↥(torsion E)) ≃+ ↥(torsion M))) :
    Finite ↥(torsion E) ∧ (∃ a : ℕ, ∀ x ∈ torsion M, (p^a : ℕ) • x = 0) ∧
    (IsAddTorsionFree M ∨ Infinite ↥(torsion M)) := by
  obtain ⟨f⟩ := h
  obtain ⟨a,ha⟩ := bounded (p := p) (E := E)
  refine ⟨finite_torsion (p := p) (E := E),⟨a,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := f.surjective ⟨x,hx⟩
    have he : (p^a : ℕ) • y = 0 := by
      apply Finsupp.ext
      intro i
      rw [Finsupp.smul_apply,Finsupp.zero_apply]
      have hh (z : tor D E) : (p^a : ℕ) • z = 0 := by
        rw [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow,ha]
      exact hh (y i)
    have hh := congrArg f he
    rw [map_nsmul,hy,map_zero] at hh
    exact congrArg Subtype.val hh
  by_cases ht : ∃ x : torsion E, x ≠ 0
  · obtain ⟨x,hx⟩ := ht
    exact .inr (Infinite.of_injective (fun i : ℕ × ℕ => f (Finsupp.single i x))
      (f.injective.comp (Finsupp.single_left_injective hx)))
  push Not at ht
  left
  refine isAddTorsionFree_iff_torsion_eq_bot.mpr (eq_bot_iff.mpr fun x hx => ?_)
  obtain ⟨y,hy⟩ := f.surjective ⟨x,hx⟩
  rw [show y = 0 from Finsupp.ext (fun i => ht (y i)),map_zero] at hy
  exact congrArg Subtype.val hy.symm

end PlaneTorsion
end

noncomputable section
namespace PlaneDiagonal
open Module AddCommGroup AllOrders IntegralLines

variable {p : ℕ} [hp : Fact p.Prime] (Γ : Subgroup (Plane p))
local notation "D" => PadicInt p

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 300000

/-- A bounded countable sum of copies of a single finite p-group. -/
theorem plane_classification (hg : Γ.FG) (hd : Dense (Γ : Set (Plane p))) :
    ArrayFormula (lattice Γ).subtype (M Γ) ∧
    Finite ↥(torsion (invariant (lattice Γ).subtype)) ∧
    (∃ a : ℕ, ∀ x ∈ torsion (M Γ), (p^a : ℕ) • x = 0) ∧
    (IsAddTorsionFree (M Γ) ∨ Infinite ↥(torsion (M Γ))) := by
  let : Module.Finite ℤ (lattice Γ) := finite_lattice Γ hg
  obtain ⟨_,f,_,ht⟩ := plane_theorem Γ hg hd
  have he := additive_formula Γ (lattice Γ).subtype f ht
  unfold ArrayFormula at he
  let : Module.Finite D (invariant (lattice Γ).subtype) := by
    unfold invariant PlaneLines.exteriorQuotient
    infer_instance
  have h := PlaneTorsion.classify (p := p) (M := M Γ)
    (E := invariant (lattice Γ).subtype) he
  exact ⟨he,h⟩

end PlaneDiagonal
end
