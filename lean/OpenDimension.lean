module

public import DenseLine
public import OpenCoordinates
public import FiniteTensor
public import PlaneClassification

/-!
The one-dimensional assertion for a general finitely generated dense
subgroup, and the resulting classification whenever the ambient compact
group, possibly noncommutative, has an open copy of the plane.
-/

@[expose] public section

noncomputable section
namespace CyclicAmbient
open Multiplicative CompletedMaps

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [hp : Fact p.Prime] (Γ : Subgroup G)
local notation "D" => PadicInt p
local notation "Z" => Multiplicative (PadicInt p)

attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 320000

theorem open_line (hg : Γ.FG) (hd : Dense (Γ : Set G)) (U : Subgroup G)
    (ho : IsOpen (U : Set G)) (f : U ≃ₜ* Z) : IsAddTorsionFree (T D Γ) := by
  let Δ := transport (Γ.comap U.subtype) f
  let : IsAddTorsionFree (T D Δ) := dense_line Δ
    (transport_fg _ _ (fg_open Γ U ho hg)) (transport_dense _ _ (dense_open Γ U ho hd))
  obtain ⟨e⟩ := open_coordinates Γ U D ho hd f
  exact Function.Injective.isAddTorsionFree e.toLinearMap.toAddMonoidHom e.injective

theorem finite_or_open_line [T1Space G] (hg : Γ.FG) (hd : Dense (Γ : Set G))
    (h : Finite G ∨ ∃ U : Subgroup G, IsOpen (U : Set G) ∧ Nonempty (U ≃ₜ* Z)) :
    IsAddTorsionFree (T D Γ) := by
  rcases h with hf | ⟨U,ho,⟨f⟩⟩
  · exact finite_torsion_free Γ hd D
  exact open_line Γ hg hd U ho f

end CyclicAmbient
end

noncomputable section
namespace PlaneDiagonal
open CompletedMaps AddCommGroup AllOrders
variable {C Y X ι : Type} [Finite ι] [AddCommGroup C] [AddCommGroup Y] [AddCommGroup X]

theorem finite_multiplicity (e : C ≃+ ↥(torsion Y)) (g : X ≃+ (ι → Y)) :
    Nonempty ((ι →₀ C) ≃+ ↥(torsion X)) := by
  let q := (Finsupp.linearEquivFunOnFinite ℤ Y ι).toAddEquiv.trans g.symm
  obtain ⟨s⟩ := PlaneSupport.restrict_torsion q.toAddMonoidHom q.injective
    (fun x _ => q.surjective x)
  obtain ⟨t⟩ := PlaneSupport.direct_torsion (ι := ι) (C := Y)
  exact ⟨((Finsupp.mapRange.addEquiv e).trans t).trans s⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [hp : Fact p.Prime] (Γ : Subgroup G) (U : Subgroup G)
local notation "D" => PadicInt p

attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 350000

/-- The open-plane formula also applies in a noncommutative ambient group. -/
theorem open_plane (hg : Γ.FG) (hd : Dense (Γ : Set G)) (ho : IsOpen (U : Set G))
    (f : U ≃ₜ* Plane p) :
    let Δ := transport (Γ.comap U.subtype) f
    Nonempty (((G ⧸ U) →₀ ((ℕ × ℕ) →₀ ↥(torsion (invariant (lattice Δ).subtype)))) ≃+
      ↥(torsion (T D Γ))) := by
  let Δ := transport (Γ.comap U.subtype) f
  have ht := (plane_classification Δ
    (transport_fg _ _ (fg_open Γ U ho hg)) (transport_dense _ _ (dense_open Γ U ho hd))).1
  unfold ArrayFormula at ht
  let e := Classical.choice ht
  let g := Classical.choice (open_coordinates Γ U D ho hd f)
  let q : T D Δ ≃+ M Δ := (ordinary D Δ).toAddEquiv
  let r := g.toAddEquiv.trans (AddEquiv.arrowCongr (Equiv.refl (G ⧸ U)) q)
  let : Finite (G ⧸ U) := U.quotient_finite_of_isOpen ho
  have h := finite_multiplicity (ι := G ⧸ U) (X := T D Γ) (Y := M Δ) e r
  exact h

end PlaneDiagonal
end
