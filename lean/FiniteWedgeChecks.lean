module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Ring

/-!
# Integer minors in the lattice test

Use the order U₀,…,Uₙ₋₁,Z₀,…,Zₙ₋₁ on the coordinates. For every
positive weight vector the residual wedges have three nonzero positions
and disjoint supports. Their contents are gcds of the two weights.
-/

@[expose] public section

namespace FiniteChecks
variable {n : ℕ}

/-- Horizontal coordinates followed by mixed coordinates, as in the integer matrix. -/
abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def number : Index n → ℕ
  | .inl i => i.val
  | .inr i => n + i.val

def horizontal (i : Fin n) : Index n → ℤ
  | .inl j => if j = i then 1 else 0
  | .inr _ => 0

def vertical (m : Fin n → ℕ) (i : Fin n) : Index n → ℤ
  | .inl j => if j = i then -1 else 0
  | .inr j => if j = i then (m i : ℤ) else 0

def minor (f g : Index n → ℤ) (x y : Index n) : ℤ :=
  f x * g y - f y * g x

def remainder (m : Fin n → ℕ) (i j : Fin n) (x y : Index n) : ℤ :=
  minor (vertical m i) (vertical m j) x y -
    minor (horizontal i) (horizontal j) x y

/-- Subtracting the horizontal wedge cancels its pivot. -/
theorem pivot (m : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    minor (vertical m i) (vertical m j) (.inl i) (.inl j) = 1 ∧
    minor (horizontal i) (horizontal j) (.inl i) (.inl j) = 1 := by
  simp [minor, vertical, horizontal, h.ne, h.ne']

theorem remainder_formula (m : Fin n → ℕ) {i j : Fin n} (h : i < j)
    (x y : Index n) (hxy : number x < number y) :
    remainder m i j x y =
      if (x, y) = (.inl i, .inr j) then -(m j : ℤ)
      else if (x, y) = (.inl j, .inr i) then (m i : ℤ)
      else if (x, y) = (.inr i, .inr j) then (m i : ℤ) * m j
      else 0 := by
  cases x <;> cases y <;> simp only [number] at hxy
  · simp [remainder, minor, vertical, horizontal]
    split_ifs <;> decide
  · simp [remainder, minor, vertical, horizontal]
    split_ifs <;> omega
  · omega
  · simp [remainder, minor, vertical, horizontal]
    split_ifs <;> omega

def footprint (i j : Fin n) : Finset (Index n × Index n) :=
  {(.inl i, .inr j), (.inl j, .inr i), (.inr i, .inr j)}

theorem footprint_size {i j : Fin n} (h : i < j) :
    (footprint i j).card = 3 := by
  simp [footprint, h.ne, Finset.card_insert_of_notMem]

theorem separate_pairs {i j k l : Fin n} (h : i < j) (h' : k < l)
    (hne : (i, j) ≠ (k, l)) :
    Disjoint (footprint i j) (footprint k l) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [footprint, Finset.mem_insert, Finset.mem_singleton] at hu hu'
  rcases hu with rfl|rfl|rfl <;> simp at hu' <;>
    simp only [ne_eq, Prod.mk.injEq] at hne <;> omega

theorem touched (m : Fin n → ℕ) (hm : ∀ i, m i ≠ 0) {i j : Fin n} (h : i < j)
    (x y : Index n) :
    (number x < number y ∧ remainder m i j x y ≠ 0) ↔ (x, y) ∈ footprint i j := by
  constructor
  · rintro ⟨hxy,hn⟩
    rw [remainder_formula m h x y hxy] at hn
    simp only [footprint, Finset.mem_insert, Finset.mem_singleton]
    split at hn
    · exact .inl ‹_›
    split at hn
    · exact .inr (.inl ‹_›)
    split at hn
    · exact .inr (.inr ‹_›)
    contradiction
  · simp only [footprint, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor
    all_goals first | (simp only [number]; omega) |
      (rw [remainder_formula m h _ _ (by simp only [number]; omega)]; simp [h.ne, h.ne',hm])

def divisor (m : Fin n → ℕ) (i j : Fin n) : ℕ :=
  let b := remainder m i j
  Nat.gcd (b (.inl j) (.inr i)).natAbs
    (Nat.gcd (b (.inl i) (.inr j)).natAbs (b (.inr i) (.inr j)).natAbs)

theorem divisor_value (m : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    divisor m i j = Nat.gcd (m i) (m j) := by
  simp [divisor, remainder, minor, vertical, horizontal, h.ne, h.ne', Int.natAbs_mul]

theorem divisor_power (p : ℕ) (a : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    divisor (fun k => p ^ a k) i j = p ^ min (a i) (a j) := by
  rw [divisor_value _ h]
  rcases le_total (a i) (a j) with he|he
  · rw [min_eq_left he, Nat.gcd_eq_left (pow_dvd_pow p he)]
  rw [min_eq_right he, Nat.gcd_eq_right (pow_dvd_pow p he)]

theorem divisor_example :
    let m := fun i : Fin 3 => 2 ^ (i.val+1)
    [divisor m 0 1, divisor m 0 2, divisor m 1 2] = [2, 2, 4] := by decide

/-- For each of the three primes, the lengths in the test are two through five. -/
def familyCount (r : ℕ) := Fintype.card (Fin 3 × (Fin r → Fin 4))

theorem family_total :
    familyCount 2 + familyCount 3 + familyCount 4 + familyCount 5 = 4080 := by
  simp only [familyCount, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  decide

end FiniteChecks
