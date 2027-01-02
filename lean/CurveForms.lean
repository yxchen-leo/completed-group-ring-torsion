module

public import CurveFields
public import Mathlib.FieldTheory.Finite.Basic

/-!
Extension of independence from the prime field by subtraction of
a normalized relation and its inverse Frobenius transform.
-/

@[expose] public section
noncomputable section
namespace CurveForms

variable (p : ℕ) [hp : Fact p.Prime]
variable {C : Type} [Field C] [CharP C p] [PerfectRing C p]
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module C V]

/-- A subspace of relations over a perfect constant field that is stable
under inverse Frobenius is generated over its prime field for the purpose
of testing linear independence. -/
theorem extend (v : ι → V) (h : LinearIndependent (⊥ : Subfield C) v)
    (stable : ∀ c : ι → C, (∑ i, (c i)^p • v i) = 0 → (∑ i, c i • v i) = 0) :
    LinearIndependent C v := by
  classical
  let L := Fintype.linearCombination C v
  have aux (s : Finset ι) (x : ι → C) (hx : L x = 0)
      (hs : ∀ i, i ∉ s → x i = 0) : x = 0 := by
    induction s using Finset.strongInductionOn generalizing x with
    | _ s ih =>
      by_contra hne
      obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra! he
        exact hne (funext he)
      have his : i ∈ s := by by_contra hn; exact hi (hs i hn)
      let y := (x i)⁻¹ • x
      let z := fun j => (frobeniusEquiv C p).symm (y j)
      have hy : L y = 0 := by rw [show y = _ from rfl,map_smul,hx,smul_zero]
      have hz (j) : (z j)^p = y j := (frobeniusEquiv C p).apply_symm_apply _
      have he : L z = 0 := stable z (by simp only [hz]; exact hy)
      have hyi : y i = 1 := inv_mul_cancel₀ hi
      have hd : y - z = 0 := by
        refine ih _ (Finset.erase_ssubset his) _ (by rw [map_sub,hy,he,sub_zero]) ?_
        intro j hj
        by_cases hie : j = i
        · subst j
          simp [z,hyi]
        have hyj : y j = 0 := by
          simp [y,hs j (fun hjs => hj (Finset.mem_erase.mpr ⟨hie,hjs⟩))]
        simp [z,hyj]
      have hc (j) : y j ∈ (⊥ : Subfield C) := by
        apply (Subfield.mem_bot_iff_pow_eq_self C p).mpr
        exact (congrArg (fun t => t ^ p) (congrFun (sub_eq_zero.mp hd) j)).trans (hz j)
      let u : ι → (⊥ : Subfield C) := fun j => ⟨y j,hc j⟩
      have hi0 : y i = 0 := congrArg Subtype.val (Fintype.linearIndependent_iff.mp h u hy i)
      exact one_ne_zero (hyi.symm.trans hi0)
  refine Fintype.linearIndependent_iff.mpr fun x hx i => ?_
  exact congrFun (aux Finset.univ x hx (by simp)) i

variable {J K : Type} [Field K] [Algebra C K] [CharP K p]

/-- For a separating family of coordinates of logarithmic forms, the
displayed identity for each coordinate implies descent of all relations. -/
theorem log_independent (v : ι → V) (h : LinearIndependent (⊥ : Subfield C) v)
    (eval : J → V →ₗ[C] K) (d : J → K →ₗ[C] K)
    (separates : ∀ z, (∀ j, eval j z = 0) → z = 0)
    (log_identity : ∀ j i, d j (eval j (v i)) = -(eval j (v i)) ^ p) :
    LinearIndependent C v := by
  apply extend p v h
  intro c hc
  apply separates
  intro j
  have ht := congrArg (d j) (congrArg (eval j) hc)
  simp only [map_sum,map_smul,log_identity,smul_neg,Finset.sum_neg_distrib,map_zero,
    neg_eq_zero] at ht
  apply frobenius_inj K p
  rw [map_zero,frobenius_def,map_sum,sum_pow_char]
  simpa only [map_smul,Algebra.smul_def,mul_pow,map_pow] using ht

end CurveForms
end
