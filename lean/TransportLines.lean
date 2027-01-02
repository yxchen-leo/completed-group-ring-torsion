module

public import KoszulWedges

/-!
Transport of the line quotient. Both directions can be checked
on decomposable pairs, allowing different index sets for the lines.
-/

@[expose] public section

noncomputable section
namespace PlaneLines
open Module PlaneKoszul

variable {D M N : Type} [CommRing D] [AddCommGroup M] [AddCommGroup N]
  [Module D M] [Module D N]

def square (e : M ≃ₗ[D] N) : (⋀[D]^2 M) ≃ₗ[D] (⋀[D]^2 N) :=
  LinearEquiv.ofBijective (exteriorPower.map 2 e.toLinearMap)
    ⟨exteriorPower.map_injective e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply),
      exteriorPower.map_surjective e.surjective⟩

theorem map_pair (f : M →ₗ[D] N) (x y : M) :
    exteriorPower.map 2 f (wed D x y) = wed D (f x) (f y) := by
  rw [wed,wed,exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem square_pair (e : M ≃ₗ[D] N) (x y : M) :
    square e (wed D x y) = wed D (e x) (e y) := map_pair e.toLinearMap x y

theorem span_pairs {S : Set M} {B : Submodule D (⋀[D]^2 M)}
    (hs : ∀ a ∈ S, ∀ b ∈ S, wed D a b ∈ B)
    {x y : M} (hx : x ∈ Submodule.span D S) (hy : y ∈ Submodule.span D S) :
    wed D x y ∈ B := by
  have h (a : M) (ha : a ∈ S) :
      Submodule.span D S ≤ B.comap (wedRight D a) :=
    Submodule.span_le.mpr (fun b hb => hs a ha b hb)
  have h' : Submodule.span D S ≤ B.comap (wedRight D y) := by
    refine Submodule.span_le.mpr fun a ha => ?_
    change wed D y a ∈ B
    rw [wed_neg]
    exact B.neg_mem (h _ ha hy)
  rw [wed_neg]
  exact B.neg_mem (h' hx)

variable {p : ℕ} [Fact p.Prime] {X : Type} [AddCommGroup X] [Module (PadicInt p) X]
local notation "R" => PadicInt p

theorem contains_pair {S : Submodule R X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    wed R x y ∈ line S := ⟨wed R (⟨x,hx⟩ : S) ⟨y,hy⟩,map_pair S.subtype _ _⟩

theorem line_le {S : Submodule R X} {B : Submodule R (⋀[R]^2 X)}
    (h : ∀ x ∈ S, ∀ y ∈ S, wed R x y ∈ B) : line S ≤ B := by
  rintro _ ⟨w,rfl⟩
  refine PlaneKoszul.induction (fun t => exteriorPower.map 2 S.subtype t ∈ B) w
    (fun a b => ?_) (by rw [map_zero]; exact B.zero_mem)
    (fun a b ha hb => by rw [map_add]; exact B.add_mem ha hb)
    (fun r a ha => by rw [map_smul]; exact B.smul_mem r ha)
  rw [map_pair]
  exact h _ a.property _ b.property

variable {Y L J : Type} [AddCommGroup Y] [Module (PadicInt p) Y]

theorem move_lines (f : X ≃ₗ[R] Y)
    (s : L → Submodule R X) (t : J → Submodule R Y)
    (h : ∀ l, ∃ j, ∀ x ∈ s l, f x ∈ t j) :
    (boundaries s).map (square f).toLinearMap ≤ boundaries t := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun l => line_le ?_
  obtain ⟨j,hj⟩ := h l
  intro x hx y hy
  change square f (wed R x y) ∈ boundaries t
  rw [square_pair]
  exact (le_iSup (fun j => line (t j)) j) (contains_pair (hj _ hx) (hj _ hy))

def change_lines (f : X ≃ₗ[R] Y)
    (s : L → Submodule R X) (t : J → Submodule R Y)
    (h : ∀ l, ∃ j, ∀ x ∈ s l, f x ∈ t j)
    (h' : ∀ j, ∃ l, ∀ y ∈ t j, f.symm y ∈ s l) :
    ((⋀[R]^2 X) ⧸ boundaries s) ≃ₗ[R] ((⋀[R]^2 Y) ⧸ boundaries t) :=
  Submodule.Quotient.equiv _ _ (square f) (by
    refine le_antisymm (move_lines f _ _ h) ?_
    intro y hy
    refine ⟨square f.symm y,move_lines f.symm t s h' ⟨y,hy,rfl⟩,?_⟩
    change exteriorPower.map 2 f.toLinearMap (exteriorPower.map 2 f.symm.toLinearMap y) = y
    rw [← LinearMap.comp_apply,← exteriorPower.map_comp,
      show f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id from
        LinearMap.ext f.apply_symm_apply,exteriorPower.map_id,LinearMap.id_apply])

end PlaneLines
end
