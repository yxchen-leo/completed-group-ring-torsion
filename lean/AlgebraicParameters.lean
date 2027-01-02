module

public import PowerProducts
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
An algebraic parameter for every size and prime. Use the exponent
prime itself as the Eisenstein prime, and a root near one from Hensel's
lemma. The separate binary example has ninth power three.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {q c l n : ℕ}
local notation "D" => PadicInt p
local notation "K" => Padic p

theorem eisenstein (hl : l.Prime) (hq : 0 < q)
    (hc : l ∣ c) (hc' : ¬ l^2 ∣ c) : Irreducible (X^q - C (c : ℤ)) := by
  have hl' := Nat.prime_iff_prime_int.mp hl
  have he := monic_X_pow_sub_C (c : ℤ) hq.ne'
  have hd := degree_X_pow_sub_C hq (c : ℤ)
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hl'.ne_zero).mpr hl') ?_ ?_ ?_ ?_ he.isPrimitive
  · rw [he.leadingCoeff]
    exact ((Ideal.span_singleton_prime hl'.ne_zero).mpr hl').one_notMem
  · intro i hi
    rw [hd,Nat.cast_lt] at hi
    rw [coeff_sub,coeff_X_pow,ite_eq_right hi.ne,zero_sub,Ideal.mem_span_singleton,coeff_C]
    split
    · exact dvd_neg.mpr (by exact_mod_cast hc)
    simp
  · rw [hd]
    exact_mod_cast hq
  rw [coeff_sub,coeff_X_pow,ite_eq_right hq.ne,zero_sub,coeff_C_zero,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,dvd_neg]
  exact_mod_cast hc'

theorem rational_irreducible (hl : l.Prime) (hq : 0 < q)
    (hc : l ∣ c) (hc' : ¬ l^2 ∣ c) : Irreducible (X^q - C (c : ℚ)) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_sub_C (c : ℤ) hq.ne').isPrimitive).mp (eisenstein hl hq hc hc')
  simpa using h

theorem unit_root (hq : ¬ p ∣ q) (hc : c ≡ 1 [MOD p]) :
    ∃ t : D, t^q = (c : D) := by
  let F : ℤ[X] := X^q - C (c : ℤ)
  have h0 : ‖aeval (1 : D) F‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
    have hd := map_dvd (Int.castRingHom D) hc.dvd
    simpa [F] using hd
  have h1 : ‖aeval (1 : D) (derivative F)‖ = 1 := by
    have := PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hq)
    simpa [F,derivative_X_pow] using this
  obtain ⟨t,ht,_⟩ := hensels_lemma (F := F) (a := (1 : D)) (by rwa [h1,one_pow])
  exact ⟨t,by simpa [F,sub_eq_zero] using ht⟩

theorem parameter_degree (t : D) (ht : t^q = (c : D)) (hq : 0 < q)
    (hi : Irreducible (X^q - C (c : ℚ))) :
    (minpoly ℚ (algebraMap D K t)).natDegree = q := by
  have h : aeval (algebraMap D K t) (X^q - C (c : ℚ)) = 0 := by
    have hh := congrArg (algebraMap D K) ht
    simpa [sub_eq_zero] using hh
  rw [← minpoly.eq_of_irreducible_of_monic hi h (monic_X_pow_sub_C _ hq.ne'),
    natDegree_X_pow_sub_C]

theorem independent_of_degree (t : D)
    (hd : (n+1)*(n+1) ≤ (minpoly ℚ (algebraMap D K t)).natDegree) :
    Independent t n := by
  let i := Fin.castLE hd
  have h := (linearIndependent_pow («K» := ℚ) (algebraMap D K t)).comp i (Fin.castLE_injective hd)
  have hr : LinearIndependent ℤ (fun j : Fin ((n+1)*(n+1)) => (algebraMap D K t)^j.val) :=
    h.restrict_scalars (fun a b hab => Int.cast_injective (α := ℚ)
      (by simpa [zsmul_eq_mul] using hab))
  unfold Independent
  refine LinearIndependent.of_comp (algebraMap D K).toAddMonoidHom.toIntLinearMap ?_
  convert hr using 1
  funext j
  exact map_pow (algebraMap D K) t j.val

theorem degree_example (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ∃ (q c : ℕ) (t : PadicInt p), q.Prime ∧ p < q ∧ (n+1)*(n+1) ≤ q ∧
      t^q = (c : PadicInt p) ∧ (minpoly ℚ (algebraMap (PadicInt p) (Padic p) t)).natDegree = q ∧
      Independent t n := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max (p+1) ((n+1)*(n+1)))
  obtain ⟨hl,hn⟩ := max_le_iff.mp hq
  have hc := hp.out.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp.out hprime).mp
    (show p ≠ q by omega))
  obtain ⟨c,ha,hb⟩ := Nat.chineseRemainder (hc.pow_right 2) 1 q
  have he := (hb.dvd_iff (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0))).mpr (dvd_refl q)
  have hne : ¬ q^2 ∣ c := by
    intro h
    have hs := Nat.le_of_dvd hprime.pos ((hb.dvd_iff (dvd_refl _)).mp h)
    exact (show q < q^2 by nlinarith [hprime.two_le]).not_ge hs
  obtain ⟨t,ht⟩ := unit_root (hp.out.coprime_iff_not_dvd.mp hc) ha
  have hd := parameter_degree t ht hprime.pos (rational_irreducible hprime hprime.pos he hne)
  exact ⟨q,c,t,hprime,hl,hn,ht,hd,independent_of_degree t (hd.symm ▸ hn)⟩

theorem binary_nine :
    ∃ t : PadicInt 2, t^9 = 3 ∧ Independent t 2 := by
  obtain ⟨t,ht⟩ := unit_root (p := 2) (q := 9) (c := 3) (by decide) (by decide)
  have hd := parameter_degree t ht (by decide)
    (rational_irreducible (l := 3) (by decide) (by decide) (by decide) (by decide))
  exact ⟨t,by norm_num at ht; exact ht,independent_of_degree t (by rw [hd])⟩

end PowerPlane
end
