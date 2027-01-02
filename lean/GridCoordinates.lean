module

public import GridVector
public import CyclicSupport
public import OriginComparison

/-!
Transport the actual line boundary module to the two blocks. The isomorphism
on torsion is induced by the supported class of the stated primitive vector,
with the coordinate axes fixed.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open PlaneDiagonal PlaneLines PlaneKoszul PlaneTorsion IntegralLines
open scoped TensorProduct
variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (a : Fin n → ℕ)
local notation "D" => PadicInt p
local notation "P" => ((Fin n → D) × (Fin n → D))
local notation "e" => embed t a
local notation "b" => basis n
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 460000

theorem relations_in_columns (h : Independent t n) :
    (AxisWedges.rel p a).map (PlaneLines.square (split p n)).symm.toLinearMap =
      lineSpan e b := by
  rw [← projected_rel t a h]
  have hs (x : V e) : (split p n).symm (columns t a x) =
      coordinates e b (axes t a) x := (split p n).symm_apply_apply _
  have hs' : (PlaneLines.square (split p n)).symm = PlaneLines.square (split p n).symm := by
    apply LinearEquiv.ext
    intro v
    induction v using PlaneKoszul.induction with
    | pure u v =>
      apply (PlaneLines.square (split p n)).injective
      rw [LinearEquiv.apply_symm_apply,square_pair,square_pair,
        LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | smul r x hx => rw [map_smul,map_smul,hx]
  rw [hs']
  refine compare_pairs (split p n).symm (projected t a) (relators e b) ?_ ?_
  · rintro l _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [LinearEquiv.coe_coe,hs,hs]
    exact actual_pair e b (axes t a) (embed_injective t a h) l x hx y hy
  intro z hz
  obtain ⟨l,x,hx,y,hy,hxy⟩ := relators_in e b (axes t a) z hz
  exact ⟨l,_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by rw [LinearEquiv.coe_coe,hs,hs,hxy]⟩

end PowerPlane
end

noncomputable section
namespace PowerPlane
open PlaneDiagonal PlaneAlgebra PlaneTorsion SeriesLocal
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (k : ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
local notation "u" => embed t (same k)
local notation "b" => basis 2
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 460000

abbrev gridForm := form (tailRel D (letters u) (Multiplicative.ofAdd ∘ b))

theorem prescribed_vector (h : Independent t 2) :
    ∃ f : (H ⧸ PrincipalParts.multiples p k) ≃ₗ[S] tor S (E ⧸ (gridForm t k).range),
    ∀ z, (f ((PrincipalParts.multiples p k).mkQ z)).val =
      psi (tail_diagonal u b) (z ⊗ₜ[D] vector p k) := by
  let : LinearOrder (Tail 2) := LinearOrder.lift' (Fintype.equivFin (Tail 2))
    (Fintype.equivFin (Tail 2)).injective
  have hc := exact_comparison u b (embed_injective t _ h) (axes t _)
  have hr := hc.pull (PlaneLines.square (split p 2)).symm (relations_in_columns t _ h)
  have hd := single_equiv k (gen p k) hr (readGen p k) (period p k) (remainder p k)
  refine ⟨hd.choose,fun z => (hd.choose_spec z).trans ?_⟩
  rw [LinearMap.comp_apply,push_tmul,LinearEquiv.coe_coe,gen_vector]

end PowerPlane
end
