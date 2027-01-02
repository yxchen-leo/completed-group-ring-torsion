module

public import IntegralLines

/-!
Rational independence of the indicated powers, expressed by integer
coefficients. Products of the two coordinate lists have unique coefficient
matrices, since their exponents enumerate a square without repetition.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open Module
variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p)
local notation "D" => PadicInt p

@[simp] theorem A_zero : A t n 0 = 1 := pow_zero _
@[simp] theorem B_zero : B t n 0 = 1 := by simp [B]

theorem independence (h : Independent t n) :
    LinearIndependent ℤ (fun ij : Fin (n+1) × Fin (n+1) => A t n ij.1 * B t n ij.2) := by
  let φ : Fin (n+1) × Fin (n+1) → Fin ((n+1)*(n+1)) := fun x => finProdFinEquiv x.swap
  have hi : Function.Injective φ := finProdFinEquiv.injective.comp Prod.swap_injective
  have he : (fun ij : Fin (n+1) × Fin (n+1) => A t n ij.1 * B t n ij.2) =
      (fun k : Fin ((n+1)*(n+1)) => t^k.val) ∘ φ := by
    funext x
    simp [φ,A,B,finProdFinEquiv_apply_val,pow_add]
  rw [he]
  exact LinearIndependent.comp h _ hi

theorem evalA_zero (h : Independent t n) (x : Fin (n+1) → ℤ) :
    Fintype.linearCombination ℤ (A t n) x = 0 ↔ x = 0 := by
  have hi := (independence t h).comp (fun i => (i,0)) (fun _ _ he => congrArg Prod.fst he)
  simp only [Function.comp_def,B_zero,mul_one] at hi
  rw [Fintype.linearCombination_apply]
  exact ⟨fun e => funext (Fintype.linearIndependent_iff.mp hi x e),
    fun e => by simp [e]⟩

theorem evalB_zero (h : Independent t n) (x : Fin (n+1) → ℤ) :
    Fintype.linearCombination ℤ (B t n) x = 0 ↔ x = 0 := by
  have hi := (independence t h).comp (fun j => (0,j)) (fun _ _ he => congrArg Prod.snd he)
  simp only [Function.comp_def,A_zero,one_mul] at hi
  rw [Fintype.linearCombination_apply]
  exact ⟨fun e => funext (Fintype.linearIndependent_iff.mp hi x e),
    fun e => by simp [e]⟩

theorem product_eval (x y : Fin (n+1) → ℤ) :
    Fintype.linearCombination ℤ (A t n) x * Fintype.linearCombination ℤ (B t n) y =
      ∑ z : Fin (n+1) × Fin (n+1), (x z.1 * y z.2) • (A t n z.1 * B t n z.2) := by
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,
    Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zsmul_eq_mul,Int.cast_mul]
  ring

theorem product_unique (h : Independent t n) {x y z w : Fin (n+1) → ℤ}
    (he : Fintype.linearCombination ℤ (A t n) x * Fintype.linearCombination ℤ (B t n) y =
      Fintype.linearCombination ℤ (A t n) z * Fintype.linearCombination ℤ (B t n) w)
    (i j : Fin (n+1)) : x i * y j = z i * w j := by
  rw [product_eval,product_eval] at he
  have hs := sub_eq_zero.mpr he
  rw [← Finset.sum_sub_distrib] at hs
  simp only [← sub_smul] at hs
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (independence t h)
    (fun b => x b.1 * y b.2 - z b.1 * w b.2) hs (i,j))

end PowerPlane
end
