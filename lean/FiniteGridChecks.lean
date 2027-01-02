module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Bool.Basic

/-!
# Counting maximal entries on the four-point grid

The test in computations/check.py counts a marked array once for each
maximal index of its support. Its shift sees exactly that marked entry.
We count the choices independently for each corner and every modulus.
-/

@[expose] public section

namespace FiniteChecks
noncomputable section

/-- A coordinatewise maximal position in the support of an array. -/
def Mark {I K : Type} [PartialOrder I] [Zero K] (i : I) (f : I → K) : Prop :=
  f i ≠ 0 ∧ ∀ j, i ≤ j → f j ≠ 0 → i = j

theorem isolate {I K : Type} [PartialOrder I] [Zero K] (i : I) (f : I → K) :
    Mark i f ↔ {j | i ≤ j ∧ f j ≠ 0} = {i} := by
  constructor
  · rintro ⟨hne, h⟩
    ext j
    exact ⟨fun h' => (h _ h'.1 h'.2).symm, fun hj => by
      obtain rfl : j = i := hj
      exact ⟨le_rfl, hne⟩⟩
  · intro h
    have hi : i ∈ {j | i ≤ j ∧ f j ≠ 0} := h.symm ▸ Set.mem_singleton i
    refine ⟨hi.2, fun j he hj => ?_⟩
    have hu : j ∈ {k | i ≤ k ∧ f k ≠ 0} := ⟨he,hj⟩
    rw [h] at hu
    exact (Set.mem_singleton_iff.mp hu).symm

abbrev Corner := Bool × Bool
variable (m : ℕ) [NeZero m]

/-- Pointwise choices after marking one corner. -/
def Allowed (i j : Corner) (v : Fin m) : Prop :=
  if i = j then v ≠ 0 else if i ≤ j then v = 0 else True

def choices (i : Corner) :
    {f : Corner → Fin m // Mark i f} ≃ (∀ j, {v : Fin m // Allowed m i j v}) where
  toFun f j := ⟨f.val j, by
    unfold Allowed
    split
    · subst j
      exact f.property.1
    · rename_i h
      split
      · exact Classical.byContradiction fun h' => h (f.property.2 j ‹i ≤ j› h')
      · trivial⟩
  invFun g := ⟨fun j => (g j).val, by
    constructor
    · simpa [Allowed] using (g i).property
    · intro j he hj
      by_contra h
      exact hj (by simpa [Allowed, h, he] using (g j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical

theorem corner_choices (i j : Corner) :
    Fintype.card {v : Fin m // Allowed m i j v} =
      if i = j then m - 1 else if i ≤ j then 1 else m := by
  by_cases h : i = j
  · simp only [Allowed, h, ↓reduceIte]
    rw [Fintype.card_subtype_compl (fun x : Fin m => x = 0),
      Fintype.card_subtype_eq, Fintype.card_fin]
  by_cases he : i ≤ j
  · simp only [Allowed, h, he, ↓reduceIte, Fintype.card_subtype_eq]
  simp only [Allowed, h, he, ↓reduceIte, Fintype.card_subtype_true, Fintype.card_fin]

def markedCount := Fintype.card (Σ i : Corner, {f : Corner → Fin m // Mark i f})

theorem grid_count :
    markedCount m = (m - 1) * (1 + 2 * m^2 + m^3) := by
  unfold markedCount
  rw [Fintype.card_sigma]
  simp_rw [fun i => Fintype.card_congr (choices m i), Fintype.card_pi, corner_choices]
  simp [Corner, Fintype.sum_prod_type, Fintype.prod_prod_type, Prod.mk_le_mk,
    show ¬ (true ≤ false) by decide]
  ring

/-- Count the tests, including arrays having two incomparable maximal entries. -/
theorem grid_total :
    markedCount 2 + markedCount 3 + markedCount 4 + markedCount 5 +
      markedCount 8 + markedCount 9 = 12727 := by
  simp only [grid_count]
  decide

end
end FiniteChecks
