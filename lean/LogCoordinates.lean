module

public import CurveForms
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
The logarithmic differential identity of Section 3, proved by polynomial
interpolation in the exponent instead of factorization after base change.
-/

@[expose] public section
noncomputable section
namespace LogCoordinates
open Polynomial
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (D : Derivation k K K)

theorem derive_coefficients (Q : K[X]) :
    ∃ R : K[X], (∀ i, R.coeff i = D (Q.coeff i)) ∧
      ∀ a : ℕ, R.eval (a:K) = D (Q.eval (a:K)) := by
  induction Q using Polynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨A,ha,ea⟩ := ih
    obtain ⟨B,hb,eb⟩ := jh
    exact ⟨A + B,by simp [ha,hb],by simp [ea,eb]⟩
  | monomial n c =>
    refine ⟨monomial n (D c),?_,?_⟩
    · intro i
      rw [coeff_monomial,coeff_monomial]
      split <;> simp
    intro a
    rw [eval_monomial,eval_monomial,D.leibniz,D.leibniz_pow,D.map_natCast]
    simp [mul_comm]

theorem unit_power (z : K) (hz : z ≠ 0) (a : ℕ) :
    D (z ^ a) = z ^ a * (a:K) * (D z / z) := by
  cases a with
  | zero => simp
  | succ n =>
    rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,pow_succ]
    field_simp

/-- Interpolate the values of the iterated logarithmic derivative at all
nonnegative integral powers. Track the top, linear and constant terms. -/
theorem interpolate (z : K) (hz : z ≠ 0) (n : ℕ) :
    ∃ Q : K[X], (∀ a : ℕ, (D : K → K)^[n+1] (z^a) = z^a * Q.eval (a:K)) ∧
      Q.coeff 0 = 0 ∧ Q.coeff 1 = (D : K → K)^[n] (D z / z) ∧
      Q.coeff (n+1) = (D z / z)^(n+1) ∧ ∀ i, n+1 < i → Q.coeff i = 0 := by
  let w := D z / z
  induction n with
  | zero =>
    refine ⟨X * C w,?_,by simp,by simp [w],by simp [w],?_⟩
    · intro a
      rw [Function.iterate_one,unit_power D z hz,eval_mul,eval_X,eval_C,mul_assoc]
    rintro (_|i) hi
    · omega
    rw [coeff_X_mul,coeff_C]
    simp [show i ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨Q,he,h₀,h₁,hd,hg⟩ := ih
    obtain ⟨R,hc,hr⟩ := derive_coefficients D Q
    refine ⟨R + X * (C w * Q),?_,?_,?_,?_,?_⟩
    · intro a
      rw [Function.iterate_succ_apply',he,D.leibniz,unit_power D z hz,eval_add,hr,
        eval_mul,eval_X,eval_mul,eval_C,smul_eq_mul,smul_eq_mul]
      dsimp [w]
      ring
    · rw [coeff_add,hc,h₀,map_zero,coeff_X_mul_zero,zero_add]
    · rw [coeff_add,hc,h₁,coeff_X_mul,coeff_C_mul,h₀,mul_zero,add_zero,Function.iterate_succ_apply']
    · rw [coeff_add,hc,hg _ (by omega),map_zero,coeff_X_mul,coeff_C_mul,hd,zero_add,
        pow_succ' _ (n+1)]
    rintro (_|i) hi
    · omega
    rw [coeff_add,hc,hg _ (by omega),map_zero,coeff_X_mul,coeff_C_mul,hg _ (by omega),
      mul_zero,add_zero]

variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem linear_term (Q : K[X]) (hu : ∀ i, p < i → Q.coeff i = 0)
    (he : ∀ a : ℕ, Q.eval (a:K) = 0) : Q.coeff 1 = -(Q.coeff p) := by
  let R := Q - monomial p (Q.coeff p) + monomial 1 (Q.coeff p)
  have hp1 := hp.out.one_lt
  have hz (i : ℕ) (hi : p ≤ i) : R.coeff i = 0 := by
    have hi1 : 1 ≠ i := by omega
    dsimp only [R]
    rw [coeff_add,coeff_sub,coeff_monomial,coeff_monomial]
    by_cases h : p = i
    · simp [h,hi1]
    simp [h,hi1,hu i (by omega)]
  have hv (a : ℕ) : R.eval (a:K) = 0 := by
    have ha : (a:K)^p = a := map_natCast (frobenius K p) a
    simp [R,he,eval_monomial,ha]
  have hR : R = 0 := by
    by_contra hn
    have lt : R.natDegree < p := by
      by_contra! hd
      exact (leadingCoeff_ne_zero.mpr hn) (hz _ hd)
    have inj : Function.Injective (fun i : Fin p => (i.val:K)) := by
      intro i j h
      have h' := (CharP.natCast_eq_natCast K p).mp h
      apply Fin.ext
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h'
    exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero R inj
      (fun i => hv i.val) (by simpa using lt))
  have hz' := congrArg (fun S : K[X] => S.coeff 1) hR
  apply eq_neg_of_add_eq_zero_left
  simpa [R,coeff_monomial,hp1.ne'] using hz'

/-- If the p-fold iterate of a derivation vanishes, then the (p-1)-st
derivative of a logarithmic derivative is its negative p-th power. -/
theorem log_identity (nilp : ∀ t : K, (D : K → K)^[p] t = 0) (z : K) (hz : z ≠ 0) :
    (D : K → K)^[p-1] (D z / z) = - (D z / z)^p := by
  obtain ⟨Q,he,_,hl,hd,ht⟩ := interpolate D z hz (p-1)
  rw [Nat.sub_add_cancel hp.out.pos] at he hd ht
  have h (a : ℕ) : Q.eval (a:K) = 0 := by
    have ha := he a
    rw [nilp] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ hz)
  rw [← hl,← hd]
  exact linear_term p Q ht h

variable {J ι V : Type} [Fintype ι] [AddCommGroup V] [Module k V]
variable [CharP k p] [PerfectRing k p]

/-- Extension of independence for logarithmic differentials using any
separating system of p-nilpotent coordinate derivations. -/
theorem extend_log_forms (v : ι → V) (h : LinearIndependent (⊥ : Subfield k) v)
    (z : ι → K) (hz : ∀ i, z i ≠ 0)
    (coord : J → V →ₗ[k] K) (ds : J → Derivation k K K)
    (separates : ∀ x, (∀ j, coord j x = 0) → x = 0)
    (hn : ∀ j t, (ds j : K → K)^[p] t = 0)
    (hc : ∀ j i, coord j (v i) = ds j (z i) / z i) : LinearIndependent k v := by
  refine CurveForms.log_independent p v h coord
    (fun j => ((ds j).toLinearMap : Module.End k K) ^ (p-1)) separates ?_
  intro j i
  rw [Module.End.pow_apply,hc]
  exact log_identity (ds j) p (hn j) (z i) (hz i)

end LogCoordinates
end
