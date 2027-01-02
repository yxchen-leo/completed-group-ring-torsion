module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
The quotient by any submodule is the direct limit of the quotients
obtained by imposing finite sets of its elements as relations.
-/

@[expose] public section
noncomputable section
namespace UniformAvoidance
open Module
open scoped Classical
variable {R F : Type} [CommRing R] [AddCommGroup F] [Module R F]
    (K : Submodule R F)

def rows (s : Finset K) : Submodule R F :=
  Submodule.span R (Subtype.val '' (s : Set K))

theorem rows_le (s : Finset K) : rows K s ≤ K :=
  Submodule.span_le.mpr (by rintro _ ⟨v,_,rfl⟩; exact v.property)

theorem rows_mono {s t : Finset K} (h : s ≤ t) : rows K s ≤ rows K t :=
  Submodule.span_mono (Set.image_mono (show (s : Set K) ⊆ t from h))

abbrev Piece (s : Finset K) := F ⧸ rows K s
def addRows (s t : Finset K) (h : s ≤ t) : Piece K s →ₗ[R] Piece K t :=
  Submodule.factor (rows_mono K h)

instance : DirectedSystem (Piece K) (addRows K · · · ·) where
  map_self s z := by
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  map_map i j k h g z := by
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl

def allRows : Module.DirectLimit (Piece K) (addRows K) →ₗ[R] F ⧸ K :=
  Module.DirectLimit.lift R _ _ _ (fun s => Submodule.factor (rows_le K s)) (by
    intro s t h z
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl)

theorem allRows_mk (s : Finset K) (v : F) :
    allRows K (Module.DirectLimit.of _ _ _ (addRows K) s (Submodule.Quotient.mk v)) =
      Submodule.Quotient.mk v := by
  unfold allRows
  rw [Module.DirectLimit.lift_of]
  rfl

theorem allRows_inj : Function.Injective (allRows K) := by
  let := Module.addCommMonoidToAddCommGroup R (M:=Module.DirectLimit _ (addRows K))
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨s,t,rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rw [allRows_mk,Submodule.Quotient.mk_eq_zero] at hz
  let t := insert (⟨v,hz⟩ : K) s
  have h : s ≤ t := Finset.subset_insert _ _
  have hv : v ∈ rows K t := Submodule.subset_span ⟨⟨v,hz⟩,Finset.mem_insert_self _ _,rfl⟩
  have hu : addRows K s t h (Submodule.Quotient.mk v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hv
  rw [← Module.DirectLimit.of_f (hij:=h),hu,map_zero]

def byRows : Module.DirectLimit (Piece K) (addRows K) ≃ₗ[R] F ⧸ K :=
  LinearEquiv.ofBijective (allRows K) ⟨allRows_inj K,by
    intro z
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective K z
    exact ⟨_,allRows_mk K ∅ v⟩⟩

end UniformAvoidance
end
