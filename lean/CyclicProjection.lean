module

public import PlaneTheorem

/-!
Plane subgroups given by an integral embedding. When the second
coordinate factors through a cyclic group, only the horizontal line can
contribute, independently of the rank of the first coordinate.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open IntegralLines AllOrders Module
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
  (u : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p

theorem covers_image : Covers u (subgroup u) := by
  intro y
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.toAdd,congrArg Multiplicative.toAdd hg⟩
  rintro ⟨g,hg⟩
  exact ⟨.ofAdd g,congrArg Multiplicative.ofAdd hg⟩

theorem dense_image (hd : DenseRange u) : Dense (subgroup u : Set (Plane p)) := by
  intro y
  have he : Set.range u = (subgroup u : Set (Plane p)) := by
    ext x
    exact (covers_image u (.ofAdd x)).symm
  rw [← he]
  exact hd y.toAdd

theorem image_range : lattice (subgroup u) = u.range := by
  ext x
  exact covers_image u (.ofAdd x)

theorem image_fg [Module.Finite ℤ G] : (subgroup u).FG := by
  have he : (lattice (subgroup u)).FG := by
    rw [image_range]
    exact Module.Finite.iff_fg.mp inferInstance
  exact (Subgroup.fg_iff_add_fg _).mpr ((Submodule.fg_iff_addSubgroup_fg _).mp he)

theorem image_rank (hu : Function.Injective u) :
    finrank ℤ (lattice (subgroup u)) = finrank ℤ G := by
  rw [image_range]
  exact (LinearEquiv.ofInjective u hu).finrank_eq.symm

theorem image_equiv (hu : Function.Injective u) :
    Nonempty (Multiplicative G ≃* (subgroup u)) := by
  let f := AddMonoidHom.toMultiplicative u.toAddMonoidHom
  have hf : Function.Injective f := fun x y h =>
    congrArg Multiplicative.ofAdd (hu (congrArg Multiplicative.toAdd h))
  exact ⟨MonoidHom.ofInjective hf⟩

def horizontalAxis (p : ℕ) [Fact p.Prime] : Lines p :=
  generated ((1,0) : PadicInt p × PadicInt p) (by simp)

theorem horizontal_mem (x : G) (h : (u x).2 = 0) :
    x ∈ U u (horizontalAxis p) := by
  rw [on_line]
  have he : u x = (u x).1 • (1,0) := by apply Prod.ext <;> simp [h]
  rw [he,inc_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem off_horizontal (hu : Function.Injective u)
    (c : G →ₗ[ℤ] ℤ) (hc : ∀ x, c x = 0 → (u x).2 = 0)
    (l : Lines p) (hl : l ≠ horizontalAxis p) :
    finrank ℤ (U u l) ≤ 1 := by
  have hi : Function.Injective (c.comp (U u l).subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp (line_disjoint u l hu _ hl)
      x.val x.property (horizontal_mem u _ (hc _ hx)))
  simpa using LinearMap.finrank_le_finrank_of_injective hi

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 300000
variable [Module.Finite ℤ G] [Free ℤ G]

theorem horizontal_only (hu : Function.Injective u)
    (c : G →ₗ[ℤ] ℤ) (hc : ∀ x, c x = 0 → (u x).2 = 0) :
    NoExterior (B := ↥(V u)) (W u) := by
  let hf := Module.free_of_finite_type_torsion_free' (R := D) (M := ↥(V u))
  have hj (l : Lines p) (hl : 2 ≤ finrank D (W u l)) : l = horizontalAxis p := by
    by_contra h
    exact (show ¬ (3 : ℕ) ≤ 1 by decide)
      ((rank_cost u l hu hl).trans (off_horizontal u hu c hc l h))
  exact @free_quotient p hp ↥(V u) (Lines p) (V u).addCommGroup (V u).module hf inferInstance
    (W u) (fun i j hij hi hj' => hij ((hj i hi).trans (hj j hj').symm)) (split_W u)

theorem free_if_cyclic_projection (hu : Function.Injective u) (hd : DenseRange u)
    (c : G →ₗ[ℤ] ℤ) (hc : ∀ x, c x = 0 → (u x).2 = 0) :
    IsAddTorsionFree (M (subgroup u)) := by
  have he := general_array (subgroup u) u hu (covers_image u) hd
  exact torsion_free_of_vanishing u he (horizontal_only u hu c hc)

end PlaneDiagonal
end
