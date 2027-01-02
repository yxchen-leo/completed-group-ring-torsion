module

public import CyclicProjection
public import BalancedMaps

/-!
A dense subgroup of the line is a retract after adjoining one
independent integer coordinate. The plane theorem then handles arbitrary
finite rank on the line.
-/

@[expose] public section

noncomputable section
namespace CyclicAmbient
open Multiplicative AllOrders CompletedMaps PlaneDiagonal

variable {p : ℕ} [hp : Fact p.Prime] (Γ : Subgroup (Multiplicative (PadicInt p)))
local notation "D" => PadicInt p
local notation "Z" => Multiplicative (PadicInt p)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 340000

abbrev lineLattice : Submodule ℤ D := Γ.toAddSubgroup.toIntSubmodule

def withInteger : ((lineLattice Γ) × ℤ) →ₗ[ℤ] (D × D) :=
  (lineLattice Γ).subtype.prodMap (Int.castAddHom D).toIntLinearMap

theorem line_finite (hg : Γ.FG) : Module.Finite ℤ (lineLattice Γ) :=
  Module.Finite.iff_fg.mpr ((Submodule.fg_iff_addSubgroup_fg _).mpr
    ((Subgroup.fg_iff_add_fg _).mp hg))

theorem line_dense (hd : Dense (Γ : Set Z)) : DenseRange (lineLattice Γ).subtype := by
  intro x
  have hr : Set.range (lineLattice Γ).subtype = ↑(lineLattice Γ) := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => (show y.val = x from hy) ▸ y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [hr]
  exact hd (.ofAdd x)

theorem extra_free (hg : Γ.FG) (hd : Dense (Γ : Set Z)) :
    IsAddTorsionFree (M (subgroup (withInteger Γ))) := by
  let : Module.Finite ℤ (lineLattice Γ) := line_finite Γ hg
  let : Module.Free ℤ (lineLattice Γ) := Module.free_of_finite_type_torsion_free'
  have hi : Function.Injective (withInteger Γ) := by
    rintro ⟨x,a⟩ ⟨y,b⟩ (h : (x.val,(a:D)) = (y.val,(b:D)))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Int.cast_injective (α := D) (congrArg Prod.snd h))
  have hd' : DenseRange (withInteger Γ) :=
    (line_dense Γ hd).prodMap PadicInt.denseRange_intCast
  refine free_if_cyclic_projection (withInteger Γ) hi hd' (LinearMap.snd _ _ _) ?_
  rintro ⟨x,n⟩ (h : n = 0)
  exact Int.cast_eq_zero.mpr h

/-- All finitely generated dense subgroups of the additive p-adic
integers, without any restriction on their abstract rank. -/
theorem dense_line (hg : Γ.FG) (hd : Dense (Γ : Set Z)) : IsAddTorsionFree (T D Γ) := by
  let i : Z →* Plane p :=
    { toFun := fun x => ofAdd (x.toAdd,0)
      map_one' := rfl
      map_mul' := fun _ _ => congrArg ofAdd (Prod.ext rfl (zero_add (0 : D)).symm) }
  let j : Plane p →* Z :=
    { toFun := fun z => ofAdd z.toAdd.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have ci : Continuous i := continuous_id.prodMk (continuous_const (y := (0 : D)))
  have cj : Continuous j := continuous_fst
  let Δ := subgroup (withInteger Γ)
  have hi (g : Z) (hg : g ∈ Γ) : i g ∈ Δ := by
    apply (covers_image (withInteger Γ) (i g)).mpr
    exact ⟨(⟨g.toAdd,hg⟩,0),Prod.ext rfl (Int.cast_zero)⟩
  have hj (g : Plane p) (hg : g ∈ Δ) : j g ∈ Γ := by
    obtain ⟨⟨x,n⟩,he⟩ := (covers_image (withInteger Γ) g).mp hg
    change ofAdd g.toAdd.1 ∈ Γ
    rw [← he]
    exact x.property
  obtain ⟨u,v,hvu⟩ := summand_of_retraction Γ D Δ i ci hi j cj hj (fun _ => rfl)
  let f := (ordinary D Δ).toLinearMap.comp u
  have hf : Function.Injective f := (ordinary D Δ).injective.comp hvu.injective
  let : IsAddTorsionFree (M Δ) := extra_free Γ hg hd
  exact Function.Injective.isAddTorsionFree f.toAddMonoidHom hf

end CyclicAmbient
end
