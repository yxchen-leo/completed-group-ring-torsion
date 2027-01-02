module

public import TwoLifts

/-!
# Finite-action checks on the two-generator word

In the first block we use the integral cyclotomic columns of IntegralColumns.
The computation starts with the commutator itself and evaluates the two
geometric sums, then the separation operator and the final translation.
-/

@[expose] public section

namespace FiniteChecks
noncomputable section
open TwoGenerators TwoGenerators.PT SemidirectProduct
variable {p b : ℕ} [hp : Fact p.Prime] {V D : Type} [CommGroup V] [CommGroup D]

/-- Sum of the p geometric quotients, in multiplicative notation. -/
def geometric (p b : ℕ) [Fact p.Prime] (s : ℕ) (v : U p b V) : U p b V :=
  ∏ j ∈ Finset.range p, ∏ i ∈ Finset.range (w p b * j), action (A p b ^ (s * i)) v

theorem geometric_tel (s n : ℕ) (v : U p b V) :
    (∏ i ∈ Finset.range n, action (A p b ^ (s * i)) (v / action (A p b ^ s) v)) =
      v / action (A p b ^ (s*n)) v := by
  have h := Finset.prod_range_div' (fun i => action (A p b ^ (s * i)) v) n
  simpa only [map_div, aa, Nat.mul_succ, mul_zero, pow_zero, map_one, MulAut.one_apply] using h

theorem geometric_clear (s : ℕ) (v : U p b V) (h : normA p b s v = 1) :
    geometric p b s (v / action (A p b ^ s) v) = v ^ p := by
  simp only [geometric, geometric_tel, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range]
  rw [← show normA p b s v = ∏ j ∈ Finset.range p,
    action (A p b ^ (s*(w p b*j))) v from rfl, h, div_one]

variable (z : Time p b → D) (g : Fin 6 → V) (t : D)

/-- First block of the commutator of X with Y X Y⁻¹ X⁻ʳ. -/
def commBlock : U p b V :=
  let W := Y p b g t * X V z / ((X V z)^r p * Y p b g t)
  (X V z * W / X V z / W).left.1

theorem comm_block_eq :
    commBlock z g t = action (A p b) (word z g t).1 / (word z g t).1 := by
  unfold commBlock
  simp only [word_eq, conjugate, ← map_div, left_inl, Prod.fst_div]
  rfl

theorem comm_pure :
    let W := Y p b g t * X V z / ((X V z)^r p * Y p b g t)
    X V z * W / X V z / W = inl (front p b V D (commBlock z g t)) := by
  rw [comm_block_eq]
  simp only [word_eq, conjugate, ← map_div]
  apply congrArg
  refine Prod.ext rfl ?_
  rw [Prod.snd_div, show (X V z).right = A p b from rfl, still_A, div_self']
  rfl

/-- The two clearing operations applied to the inverse commutator. -/
def cleared : U p b V :=
  geometric p b (r p) (geometric p b 1 (commBlock z g t)⁻¹)

theorem cleared_eq : cleared z g t = pack p b g ^ (p^2) := by
  let v := pack p b g
  let u := v / action (A p b ^ r p) v
  have h₁ : normA p b 1 v = 1 := norm_pack 1 (by rw [Nat.cast_one,one_mul]) g
  have h₂ : normA p b (r p) v = 1 := norm_pack _ (by
    simpa only [phase_one] using phase_w (1 : Time p b)) g
  have h₃ : normA p b 1 u = 1 := by
    unfold u
    rw [map_div,commute_norm,h₁,map_one,div_self']
  have ht : geometric p b 1 (commBlock z g t)⁻¹ = u ^ p := by
    rw [comm_block_eq, word_front, inv_div]
    simpa only [pow_one] using geometric_clear 1 u h₃
  rw [cleared, ht, pow_two, pow_mul]
  simpa only [u, map_pow, div_pow] using
    geometric_clear (r p) (v^p) (by rw [map_pow,h₂,one_pow])

theorem scaled_output (hN : 6 ≤ N p b) (i : Fin 6) (k : ℕ) :
    action (A p b ^ k) (inspectCol (i.val : Slot p b) (cleared z g t)) =
      col (k : Slot p b) ((g i) ^ (p^2 * N p b)) := by
  rw [cleared_eq, map_pow (inspectCol (V := V) (i.val : Slot p b)),
    map_pow (action (V := V) (A p b ^ k)), recover hN,
    ← map_pow (col (V := V) (k : Slot p b)), ← pow_mul, mul_comm (N p b)]

theorem single_output (hN : 6 ≤ N p b) (x : V) (l i : Fin 6) (k : Fin (d p b)) :
    action (A p b ^ k.val) (inspectCol (i.val : Slot p b)
      (cleared z (fun j => if j = l then x else 1) t)) =
      if i = l then col (k.val : Slot p b) (x ^ (p^2 * N p b)) else 1 := by
  rw [scaled_output _ _ _ hN]
  split <;> simp

/-- Full list of pairs used in the independent finite action tests. -/
def pairs : List (ℕ × ℕ) :=
  [(2,3),(2,4),(3,2),(3,3),(5,2),(7,1),(11,1),(13,1)]

theorem admissible {p b : ℕ} (h : (p,b) ∈ pairs) : p.Prime ∧ 6 ≤ N p b := by
  let f := fun a : ℕ × ℕ => decide (a.1.Prime ∧ 6 ≤ N a.1 a.2)
  have H : pairs.all f = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp H _ h)

def outputCount (p b : ℕ) := Fintype.card (Fin 6 × Fin 6 × Fin (d p b))

theorem action_total :
    (pairs.map fun a => outputCount a.1 a.2).sum = 19008 := by
  simp only [outputCount, Fintype.card_prod, Fintype.card_fin]
  decide

end
end FiniteChecks
