module

public import GeneralComparison
public import IntegralExterior

/-!
The full plane formula for an arbitrary finitely generated dense
subgroup, and its rank-five consequence. No choice of coordinates or
supported homology comparison is required as input.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open AllOrders IntegralLines Module PlaneTorsion AddCommGroup
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] (Γ : Subgroup (Plane p))
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)

theorem finite_lattice (hg : Γ.FG) : Module.Finite ℤ (lattice Γ) :=
  Module.Finite.iff_fg.mpr ((Submodule.fg_iff_addSubgroup_fg _).mpr
    ((Subgroup.fg_iff_add_fg _).mp hg))

theorem dense_lattice (hd : Dense (Γ : Set (Plane p))) : DenseRange (lattice Γ).subtype := by
  intro x
  have hr : Set.range (lattice Γ).subtype = ↑(lattice Γ) := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => (show y.val = x from hy) ▸ y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [hr]
  exact hd (.ofAdd x)

theorem covers_lattice : Covers (lattice Γ).subtype Γ := by
  intro y
  constructor
  · exact fun hy => ⟨⟨y.toAdd,hy⟩,rfl⟩
  rintro ⟨x,hx⟩
  have he : Multiplicative.ofAdd x.val = y := congrArg Multiplicative.ofAdd hx
  exact he ▸ (show Multiplicative.ofAdd x.val ∈ Γ from x.property)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 320000

/-- The plane theorem with the subgroup itself, quantified before the
choice of a frame. Both additive torsion subgroups carry the left action. -/
theorem plane_theorem (hg : Γ.FG) (hd : Dense (Γ : Set (Plane p))) :
    finrank D (V (lattice Γ).subtype) + 2 = finrank ℤ (lattice Γ) ∧
    ∃ f : (D × D) ≃ₗ[D] (D × D), PlaneSequence Γ (lattice Γ).subtype f ∧
      PlaneFormula Γ (lattice Γ).subtype f := by
  let : Module.Finite ℤ (lattice Γ) := finite_lattice Γ hg
  let : Module.Free ℤ (lattice Γ) := Module.free_of_finite_type_torsion_free'
  exact general_comparison Γ (lattice Γ).subtype (lattice Γ).subtype_injective
    (covers_lattice Γ) (dense_lattice Γ hd)

variable {G : Type} [AddCommGroup G] (u : G →ₗ[ℤ] (PadicInt p × PadicInt p))

theorem array_of_formula {N : Type} [AddCommGroup N] [Module A N]
    (h : TorsionFormula u N) : ArrayFormula u N := by
  obtain ⟨f⟩ := h
  let a := array (B := D) (V := ↥(tor D (invariant u)))
  exact ⟨a.symm.toAddEquiv.trans f.toAddEquiv⟩

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing

theorem additive_formula (f : (D × D) ≃ₗ[D] (D × D)) (h : PlaneFormula Γ u f) :
    ArrayFormula u (M Γ) := by
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ (variablesOf f))
  unfold PlaneFormula at h
  dsimp only at h
  exact array_of_formula u h

theorem general_array [Module.Finite ℤ G] [Free ℤ G]
    (hu : Function.Injective u) (hc : Covers u Γ) (hd : DenseRange u) :
    ArrayFormula u (M Γ) := by
  obtain ⟨_,f,_,ht⟩ := general_comparison Γ u hu hc hd
  exact additive_formula Γ u f ht

theorem no_torsion_of_vanishing {N : Type} [AddCommGroup N]
    (h : ArrayFormula u N) (hz : NoExterior (B := ↥(V u)) (W u))
    (x : N) (hx : x ∈ torsion N) : x = 0 := by
  obtain ⟨f⟩ := h
  obtain ⟨z,hz'⟩ := f.surjective ⟨x,hx⟩
  have he : z = 0 := Finsupp.ext (fun i => Subtype.ext (hz _ (z i).property))
  rw [he,map_zero] at hz'
  exact congrArg Subtype.val hz'.symm

theorem torsion_free_of_vanishing {N : Type} [AddCommGroup N]
    (h : ArrayFormula u N) (hz : NoExterior (B := ↥(V u)) (W u)) :
    IsAddTorsionFree N :=
  isAddTorsionFree_iff_torsion_eq_bot.mpr
    (eq_bot_iff.mpr fun x hx => no_torsion_of_vanishing u h hz x hx)

/-- The rank threshold, without comparison data as a hypothesis. -/
theorem rank_five (hg : Γ.FG) (hd : Dense (Γ : Set (Plane p)))
    (hm : finrank ℤ (lattice Γ) ≤ 5) : IsAddTorsionFree (M Γ) := by
  let : Module.Finite ℤ (lattice Γ) := finite_lattice Γ hg
  let : Module.Free ℤ (lattice Γ) := Module.free_of_finite_type_torsion_free'
  have h := general_array Γ (lattice Γ).subtype (lattice Γ).subtype_injective (covers_lattice Γ)
    (dense_lattice Γ hd)
  have hz := rank_five_exterior (lattice Γ).subtype (lattice Γ).subtype_injective hm
  exact torsion_free_of_vanishing (lattice Γ).subtype h hz

theorem lattice_closure (s : Set (Plane p)) :
    lattice (Subgroup.closure s) = Submodule.span ℤ (Multiplicative.toAdd '' s) := by
  have hh : (Additive.toMul ⁻¹' s : Set (Additive (Plane p))) = (Multiplicative.toAdd '' s : Set (D × D)) := by
    ext x
    constructor
    · exact fun h => ⟨x.toMul,h,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact hy
  unfold lattice
  rw [Subgroup.toAddSubgroup_closure,hh]
  change AddSubgroup.toIntSubmodule (AddSubgroup.closure (Multiplicative.toAdd '' s : Set (D × D))) = _
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  rfl

theorem five_generators (hd : Dense (Γ : Set (Plane p))) (s : Finset (Plane p))
    (hs : s.card ≤ 5) (h : Subgroup.closure (s : Set (Plane p)) = Γ) :
    IsAddTorsionFree (M Γ) := by
  classical
  apply rank_five Γ ((Subgroup.fg_iff Γ).mpr ⟨_,h,s.finite_toSet⟩) hd
  rw [← h,lattice_closure]
  let t := s.image (fun x => x.toAdd)
  rw [show (Multiplicative.toAdd '' (s : Set (Plane p))) = (t : Set (D × D)) by
    simp [t]]
  apply (finrank_span_le_card (R := ℤ) _).trans
  rw [Finset.toFinset_coe]
  exact Finset.card_image_le.trans hs

end PlaneDiagonal
end
