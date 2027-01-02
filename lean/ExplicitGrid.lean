module

public import GridFractions

/-!
On the literal balanced tensor the Section 2 entries, with the explicit
powers of Section 5, account for every torsion class. Both structure maps
and all images of elementary principal parts are part of the statement.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]

theorem tor_move (e : V ≃ₗ[R] W) : (tor R V).map e.toLinearMap = tor R W := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨n,hn,hz⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨n,hn,by rw [← map_nsmul,hz,map_zero]⟩
  intro hy
  obtain ⟨n,hn,hz⟩ := (mem y).mp hy
  exact ⟨e.symm y,(mem _).mpr ⟨n,hn,by rw [← map_nsmul,hz,map_zero]⟩,e.apply_symm_apply _⟩

def restrict_tor (e : V ≃ₗ[R] W) : tor R V ≃ₗ[R] tor R W :=
  LinearEquiv.ofSubmodules e _ _ (tor_move e)

theorem restrict_apply (e : V ≃ₗ[R] W) (v : tor R V) : (restrict_tor e v).val = e v.val := rfl

end PlaneTorsion
end

noncomputable section
namespace PowerPlane
open PlaneDiagonal PlaneAlgebra AllOrders PlaneTorsion PrincipalParts
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (k : ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
local notation "u" => embed t (same k)
local notation "b" => basis 2
local notation "x" => (MvPowerSeries.X false : S)
local notation "y" => (MvPowerSeries.X true : S)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 460000

local notation "Γ" => group t (same k)
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing

/-- The quotient map is specified on both factors, so every entry denotes
the same element as the original tensor formula. -/
theorem integral_grid (h : Independent t 2) :
    let _ := RingHom.toAlgebra (R := S) («S» := M Γ) (ringL Γ)
    ∃ ρ : E →+* M Γ, (∀ a, ρ (first D Bool a) = ringL Γ a) ∧
      (∀ a, ρ (second D Bool a) = ringR Γ a) ∧
      ∃ f : (H ⧸ multiples p k) ≃ₗ[S] tor S (M Γ), ∀ i j,
        (f ((multiples p k).mkQ (fraction p i j))).val = ρ (T t k (i+1) (j+1)) := by
  let _ := RingHom.toAlgebra (R := S) («S» := M Γ) (ringL Γ)
  have hp' := presentation_equiv Γ u b AlgEquiv.refl (represents_image u) (axes t _)
  let f := hp'.choose
  let J := equations (letters u) (tailLetters b)
  let ρ := f.symm.toRingHom.comp (Ideal.Quotient.mk J)
  refine ⟨ρ,fun a => f.symm_apply_eq.mpr (hp'.choose_spec.1 a).symm,
    fun a => f.symm_apply_eq.mpr (hp'.choose_spec.2 a).symm,?_⟩
  have hh : (gridForm t k).range = J := by
    rw [gridForm,tail_system]
    exact system_range _ _
  let q := (Submodule.quotEquivOfEq _ _ hh).restrictScalars S
  let r := (AlgEquiv.ofRingEquiv (R:=S) (f:=f) (fun a => hp'.choose_spec.1 a)).toLinearEquiv
  let g := q.trans r.symm
  have hs := prescribed_grid t k h
  refine ⟨hs.choose.trans (restrict_tor g),fun i j => ?_⟩
  rw [LinearEquiv.trans_apply,restrict_apply,hs.choose_spec]
  rfl

end PowerPlane
end
