module

public import ZerothBalance
public import FullCoefficients
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
The specialization square in degree zero for the literal tensor.
Both identifications are ring isomorphisms. Reduction on the unbalanced
tensor induces extension of scalars on the balanced tensor.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra Module Algebra.TensorProduct
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] (a : ℕ) (E : Type) [CommRing E] [Algebra (PadicInt p) E]
local notation "D" => PadicInt p
local notation "B" => ZMod (p^a)
local notation "ρ" => PadicInt.toZModPow (p:=p) a

theorem residue_base :
    let _ := (ρ).toAlgebra
    ∃ g : ModN E (p^a) ≃+* E ⊗[D] B, ∀ z : E,
      g (Ideal.Quotient.mk _ z) = z ⊗ₜ[D] (1:B) := by
  let _ := (ρ).toAlgebra
  let f := RingHom.quotientKerEquivOfSurjective (onto_power p a)
  let t : (D ⧸ RingHom.ker (ρ)) ≃ₐ[D] B :=
    AlgEquiv.ofRingEquiv (f:=f) (fun _ => rfl)
  let I := RingHom.ker (ρ)
  let e := (quotIdealMapEquivTensorQuot E I).toRingEquiv.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=D) (A₁:=E)) t).toRingEquiv
  have h : ∀ z : E, e (Ideal.Quotient.mk _ z) = z ⊗ₜ[D] (1:B) := by
    intro z
    simp only [e,RingEquiv.trans_apply,AlgEquiv.coe_toRingEquiv]
    rw [quotIdealMapEquivTensorQuot_mk]
    change z ⊗ₜ[D] t 1 = _
    rw [map_one]
  have hi : Ideal.map (algebraMap D E) I = Ideal.span {(↑(p^a) : E)} := by
    rw [show I = Ideal.span {(p:D)^a} from PadicInt.ker_toZModPow _,Ideal.map_span,
      Set.image_singleton,map_pow,map_natCast,Nat.cast_pow]
  unfold ModN
  rw [← hi]
  exact ⟨e,h⟩

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open scoped TensorProduct
open Module AllOrders PlaneAlgebra RingBalance MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G]
  (Γ : Subgroup (Plane p)) (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (b : Basis I ℤ G) (hc : Covers e Γ)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "χ" => letters e
local notation "J" => Set.range (C : D →+* A) ∪ Set.range (χ ∘ v)
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 600000

include hc

variable [Fintype I]

variable (a : ℕ)
local notation "B" => ZMod (p^a)
local notation "ρ" => PadicInt.toZModPow (p:=p) a
local notation "q" => MvPowerSeries.map (σ:=Bool) (ρ)
local notation "τ" => changeLetters e (ρ)
local notation "S" => MvPowerSeries Bool (ZMod (p^a))


theorem tensor_zeroth :
    let _ := (ρ).toAlgebra
    ∃ f : (M Γ ⊗[D] B) ≃+* zeroth τ (v),
      (∀ x, f (ringL Γ x ⊗ₜ[D] (1:B)) = zeroL τ (v) (q x)) ∧
      (∀ x, f (ringR Γ x ⊗ₜ[D] (1:B)) = zeroR τ (v) (q x)) := by
  let _ := (ρ).toAlgebra
  have h := residue_base (p:=p) a (M Γ)
  let g := h.choose
  have he (z : M Γ) : g.symm (z ⊗ₜ[D] (1:B)) = Ideal.Quotient.mk _ z :=
    g.symm_apply_eq.mpr (h.choose_spec z).symm
  have k := finite_zeroth Γ e b hc a
  refine ⟨g.symm.trans k.choose,fun x => ?_,fun x => ?_⟩
  · rw [RingEquiv.trans_apply,he]
    exact k.choose_spec.1 x
  rw [RingEquiv.trans_apply,he]
  exact k.choose_spec.2 x


theorem zeroth_specializes :
    let _ := (ρ).toAlgebra
    ∃ (g : M Γ ≃+* zeroth χ (v)) (f : (M Γ ⊗[D] B) ≃+* zeroth τ (v)),
      (∀ x, g (ringL Γ x) = zeroL χ (v) x) ∧ (∀ x, g (ringR Γ x) = zeroR χ (v) x) ∧
      ∀ r : Full D →+* Full B, FullReduction (ρ) r → ∀ t : Full D,
        f (g.symm (Ideal.Quotient.mk _ t) ⊗ₜ[D] (1:B)) = Ideal.Quotient.mk _ (r t) := by
  let _ := (ρ).toAlgebra
  have h := integral_zeroth Γ e b hc
  have u := tensor_zeroth Γ e b hc a
  let g := h.choose
  let f := u.choose
  refine ⟨g,f,h.choose_spec.1,h.choose_spec.2,fun r hr t => ?_⟩
  let Q := Ideal.Quotient.mk (zeroIdeal χ (v))
  let Q' := Ideal.Quotient.mk (zeroIdeal τ (v))
  let inc : M Γ →+* M Γ ⊗[D] B :=
    (Algebra.TensorProduct.includeLeft : M Γ →ₐ[D] M Γ ⊗[D] B).toRingHom
  let F := f.toRingHom.comp (inc.comp (g.symm.toRingHom.comp Q))
  have he : F = Q'.comp r := by
    refine (canonical D A).generates (T:=zeroth τ (v)) F (Q'.comp r) ?_ ?_
    · intro x
      change f (g.symm (zeroL χ (v) x) ⊗ₜ[D] (1:B)) = Q' (r (lft D A x))
      rw [g.symm_apply_eq.mpr (h.choose_spec.1 x).symm,hr.left]
      exact u.choose_spec.1 x
    intro x
    change f (g.symm (zeroR χ (v) x) ⊗ₜ[D] (1:B)) = Q' (r (rgt D A x))
    rw [g.symm_apply_eq.mpr (h.choose_spec.2 x).symm,hr.right]
    exact u.choose_spec.2 x
  exact DFunLike.congr_fun he t

end PlaneDiagonal
end
