module

public import CyclicCoordinates
public import GroupEquations
public import FiniteTensor

/-!
# The one-generator lower bound

The coordinate line is a retract of the plane with its two standard axes.
This proof does not require the assertion for arbitrary dense subgroups of
the line.
-/

@[expose] public section

namespace CyclicAmbient
open Topology Multiplicative AllOrders PlaneAlgebra CompletedMaps
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
local notation "D" => ℤ_[p]
local notation "Z" => Multiplicative D
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

def lattice (p : ℕ) [Fact p.Prime] := Subgroup.closure (basisWith p ∅)

theorem axes_free (p : ℕ) [Fact p.Prime] : IsAddTorsionFree (T ℤ_[p] (lattice p)) := by
  have h := literal_equations (lattice p) ∅ rfl
  rw [Set.image_empty, Set.union_empty] at h
  obtain ⟨e,_,_⟩ := h.equiv (polynomial_tensor ℤ_[p])
  have : IsAddTorsionFree (Both Bool ℤ_[p]) := both_torsion_free _ _
  let f := e.toAddMonoidHom.comp (ordinary ℤ_[p] (lattice p)).toLinearMap.toAddMonoidHom
  exact Function.Injective.isAddTorsionFree f
    (e.injective.comp (ordinary ℤ_[p] (lattice p)).injective)

theorem from_coordinates (g : G) (f : G ≃* Z) (cf : Continuous f)
    (cf' : Continuous f.symm) (hfg : f g = ofAdd 1) :
    IsAddTorsionFree (T D (Subgroup.zpowers g)) := by
  let i : G →* Plane p :=
    { toFun := fun x => hor (f x).toAdd
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y => by rw [map_mul,toAdd_mul,hor_add] }
  let j : Plane p →* G :=
    { toFun := fun z => f.symm (ofAdd z.toAdd.1)
      map_one' := f.symm.map_one
      map_mul' := fun _ _ => f.symm.map_mul _ _ }
  have ci : Continuous i := cf.prodMk (continuous_const (y := (0 : D)))
  have cj : Continuous j := cf'.comp continuous_fst
  have ha : Subgroup.zpowers g ≤ (lattice p).comap i := by
    apply Subgroup.zpowers_le.mpr
    change hor (f g).toAdd ∈ lattice p
    rw [hfg]
    exact Subgroup.subset_closure (Or.inl ⟨false,rfl⟩)
  have hb : lattice p ≤ (Subgroup.zpowers g).comap j := by
    apply (Subgroup.closure_le _).mpr
    rintro z (⟨s,rfl⟩|hz)
    · cases s
      · change f.symm (ofAdd 1) ∈ Subgroup.zpowers g
        rw [← hfg,f.symm_apply_apply]
        exact Subgroup.mem_zpowers _
      · change f.symm 1 ∈ Subgroup.zpowers g
        rw [map_one]
        exact Subgroup.one_mem _
    · exact False.elim hz
  obtain ⟨u,v,hvu⟩ := summand_of_retraction (Subgroup.zpowers g) D (lattice p)
    i ci (fun _ hx => ha hx) j cj (fun _ hx => hb hx) (fun x => f.symm_apply_apply x)
  have : IsAddTorsionFree (T D (lattice p)) := axes_free p
  exact Function.Injective.isAddTorsionFree u.toAddMonoidHom hvu.injective

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem one_generator (p : ℕ) [Fact p.Prime]
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (g : G) (hd : Dense (Subgroup.zpowers g : Set G)) :
    IsAddTorsionFree (T ℤ_[p] (Subgroup.zpowers g)) := by
  by_cases hg : IsOfFinOrder g
  · have hc : (Subgroup.zpowers g : Set G).Finite := Set.finite_coe_iff.mp hg.finite_zpowers
    have : Finite G := Set.finite_univ_iff.mp (by
      rw [← hd.closure_eq,hc.isClosed.closure_eq]
      exact hc)
    exact finite_torsion_free _ hd _
  obtain ⟨f,hf,hf',he⟩ := coordinates g hpro hd hg
  exact from_coordinates g f hf hf' he
end
end CyclicAmbient
