module

public import ActualAxes

/-!
Combine the classification, the geometric computation of all the
contributing lines and the integral elementary divisors. The resulting
description concerns the entire additive torsion subgroup.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open Module IntegralLines PlaneDiagonal PlaneLines AllOrders AddCommGroup

variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (a : Fin n → ℕ)
local notation "D" => PadicInt p
local notation "P" => ((Fin n → D) × (Fin n → D))
local notation "e" => embed t a

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 300000

theorem projected_rank (h : Independent t n) (l : Lines p) (hl : l ≠ horizontalAxis p)
    (hv : l ≠ verticalAxis p) : finrank D (projected t a l) ≤ 1 := by
  let f := columns t a
  have he := Submodule.equivMapOfInjective f.toLinearMap f.injective (W e l)
  exact he.finrank_eq.symm.trans_le (off_rank t a h l hl hv)

theorem projected_rel (h : Independent t n) :
    boundaries (projected t a) = AxisWedges.rel p a :=
  AxisWedges.boundaries_eq p a (projected t a) (horizontalAxis p) (verticalAxis p)
    (project_horizontal t a h) (project_vertical t a h) (projected_rank t a h)

theorem to_blocks (h : Independent t n) :
    Nonempty (invariant e ≃ₗ[D] ((⋀[D]^2 P) ⧸ AxisWedges.rel p a)) := by
  let f := columns t a
  have hh (l : Lines p) : ∃ j, ∀ x ∈ W e l, f x ∈ projected t a j :=
    ⟨l,fun x hx => ⟨x,hx,rfl⟩⟩
  have hv (l : Lines p) : ∃ j, ∀ y ∈ projected t a l, f.symm y ∈ W e j := by
    refine ⟨l,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change f.symm (f x) ∈ _
    rwa [f.symm_apply_apply]
  let g := change_lines (X := ↥(V e)) (Y := P) f (W e) (projected t a) hh hv
  exact ⟨g.trans (Submodule.quotEquivOfEq _ _ (projected_rel t a h))⟩

abbrev Factors (p : ℕ) (a : Fin n → ℕ) :=
  (q : AxisWedges.Pairs n) → ZMod (p ^ min (a q.val.1) (a q.val.2))

theorem finite_factors (h : Independent t n) :
    Nonempty (Factors p a ≃+ torsion (invariant e)) := by
  obtain ⟨g⟩ := to_blocks t a h
  obtain ⟨u⟩ := PlaneSupport.restrict_torsion g.symm.toLinearMap.toAddMonoidHom
    g.symm.injective (fun x _ => g.symm.surjective x)
  obtain ⟨v⟩ := AxisWedges.elementary p a
  exact ⟨v.trans u⟩

/-- Classification of the whole torsion of the literal balanced tensor
for the explicit power examples, including pairs of exponent zero. -/
theorem orders (h : Independent t n) :
    Nonempty (((ℕ × ℕ) →₀ Factors p a) ≃+ torsion (M (group t a))) := by
  have he := general_array (subgroup e) e (embed_injective t a h)
    (covers_image e) (embed_dense t a)
  unfold ArrayFormula at he
  obtain ⟨f⟩ := finite_factors t a h
  exact ⟨(Finsupp.mapRange.addEquiv f).trans (Classical.choice he)⟩

theorem all_exponents (h : Independent t n) :
    (group t a).FG ∧ Dense (group t a : Set (Plane p)) ∧
    Nonempty (Multiplicative (Word n) ≃* group t a) ∧
    finrank ℤ (lattice (group t a)) = 2 + 2 * n ∧
    Nonempty (((ℕ × ℕ) →₀ Factors p a) ≃+ torsion (M (group t a))) := by
  have hi := embed_injective t a h
  exact ⟨image_fg e,dense_image e (embed_dense t a),image_equiv e hi,
    (image_rank e hi).trans (rank_word n),orders t a h⟩

end PowerPlane
end
