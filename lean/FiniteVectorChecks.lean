module

public import FiniteActionChecks

/-!
# From monomial reduction to integral columns

Coefficients may lie in any abelian group, written multiplicatively.
For the integer calculation take Multiplicative ℤ. The map columns is
injective, so the column identities determine the reduced vectors.
-/

@[expose] public section

namespace FiniteChecks
noncomputable section
open TwoGenerators TwoGenerators.PT
variable {p b : ℕ} [hp : Fact p.Prime] {V : Type} [CommGroup V]

/-- Replacing a high power using the sole cyclotomic relation. -/
def lower (k : Slot p b) (h : ¬ k.val < d p b) (j : Fin (p-1)) : Fin (d p b) :=
  ⟨k.val - d p b + w p b * j.val, by
    have h₀ : k.val - d p b < w p b := by
      have := k.val_lt
      have := w_lt p b
      unfold d at h ⊢
      omega
    exact (Nat.add_lt_add_right h₀ (w p b * j.val)).trans_le (by
      rw [d_eq,add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ j.isLt)⟩

def monomial (k : Slot p b) (x : V) : Fin (d p b) → V :=
  if h : k.val < d p b then Pi.mulSingle ⟨k.val,h⟩ x
  else (∏ j : Fin (p-1), Pi.mulSingle (lower k h j) x)⁻¹

theorem monomial_correct (k : Slot p b) (x : V) :
    columns p b (monomial k x) = col k x := by
  unfold monomial
  split
  · rw [columns_single]
    simp only [ZMod.natCast_zmod_val]
  · rename_i h
    let i := k.val - d p b
    have hlast : (i : Slot p b) + (w p b : Slot p b) * ↑(p-1 : ℕ) = k := by
      rw [← Nat.cast_mul,← d_eq,← Nat.cast_add,Nat.sub_add_cancel (le_of_not_gt h),
        ZMod.natCast_zmod_val]
    have he := col_rel (i : Slot p b) x
    rw [← Nat.sub_add_cancel hp.out.pos,Finset.prod_range_succ,
      Nat.sub_add_cancel hp.out.pos,hlast] at he
    simp only [map_inv,map_prod,columns_single,lower,Nat.cast_add,Nat.cast_mul]
    rw [← Fin.prod_univ_eq_prod_range _ (p-1)] at he
    exact mul_eq_one_iff_inv_eq.mp he

def vector (terms : List (Slot p b × V)) : Fin (d p b) → V :=
  (terms.map fun t => monomial t.1 t.2).prod

theorem vector_correct (terms : List (Slot p b × V)) :
    columns p b (vector terms) = (terms.map fun t => col t.1 t.2).prod := by
  simp only [vector,map_list_prod,List.map_map,Function.comp_def,monomial_correct]

def actVector (g : PT p b) (f : Fin (d p b) → V) : Fin (d p b) → V :=
  ∏ i, monomial (g.aff i.val) (f i)

theorem action_correct (g : PT p b) (f : Fin (d p b) → V) :
    columns p b (actVector g f) = action g (columns p b f) := by
  simp only [actVector,map_prod,monomial_correct]
  simp only [columns,MonoidHom.mk'_apply,map_prod,act_col]

theorem action_mono (g : PT p b) (k : Slot p b) (x : V) :
    actVector g (monomial k x) = monomial (g.aff k) x := by
  apply columns_inj
  rw [action_correct,monomial_correct,monomial_correct,act_col]

theorem action_mul (g h : PT p b) (f : Fin (d p b) → V) :
    actVector (g*h) f = actVector g (actVector h f) := by
  apply columns_inj
  simp only [action_correct,map_mul,MulAut.mul_apply]

theorem action_one (f : Fin (d p b) → V) :
    actVector (1 : PT p b) f = f := by
  apply columns_inj
  rw [action_correct,map_one,MulAut.one_apply]


/-- Uniqueness of the output in the integral basis. -/
theorem output_vector {D : Type} [CommGroup D] (z : Time p b → D) (t : D)
    (hN : 6 ≤ N p b) (x : V) (l i : Fin 6) (k : Fin (d p b))
    (v : Fin (d p b) → V) :
    columns p b v = action (A p b ^ k.val) (inspectCol (i.val : Slot p b)
        (cleared z (fun j => if j = l then x else 1) t)) ↔
    v = if i = l then Pi.mulSingle k (x ^ (p^2 * N p b)) else 1 := by
  rw [single_output z t hN x l i k]
  split
  · rw [← columns_single, columns_inj.eq_iff]
  rw [← map_one (columns p b (V := V)), columns_inj.eq_iff]

end
end FiniteChecks
