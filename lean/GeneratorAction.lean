module

public import TorsionSpec
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
Cyclotomic input separation for the two-generator construction, with no
restriction to the sample primes in the executable checks.
-/

@[expose] public section

namespace GeneratorAction
def shift (p : ℕ) := if p = 2 then 2 else 1
def step (p : ℕ) := 1 + p ^ shift p

variable (p : ℕ) [hp : Fact p.Prime]

theorem coprime : p.Coprime (step p) := by
  have h : p ∣ p ^ shift p := dvd_pow_self _ (by unfold shift; split <;> decide)
  rw [hp.out.coprime_iff_not_dvd]
  intro hd
  exact hp.out.not_dvd_one ((Nat.dvd_add_left h).mp hd)

/-- The power has order exactly p^b, including the dyadic case with step five. -/
theorem order (b n : ℕ) :
    1 ≡ step p ^ n [MOD p ^ (shift p + b)] ↔ p^b ∣ n := by
  by_cases hn : n = 0
  · subst n; simp; rfl
  have hx : 1 < step p := Nat.lt_add_of_pos_right (pow_pos hp.out.pos _)
  have ht := one_lt_pow₀ hx hn
  rw [Nat.modEq_iff_dvd' ht.le]
  by_cases h : p = 2
  · subst p
    change 1 < 5 ^ n at ht
    change 2 ^ (2+b) ∣ 5 ^ n - 1 ↔ 2 ^ b ∣ n
    by_cases he : Even n
    · have hv := padicValNat.pow_two_sub_one (x := 5) (by decide) (by decide) hn he
      have h6 : padicValNat 2 6 = 1 := by
        have h := (padicValNat_dvd_iff_le (by decide : 6 ≠ 0) (p := 2) (n := 1)).mp (by decide)
        have g := mt (padicValNat_dvd_iff_le (by decide : 6 ≠ 0) (p := 2) (n := 2)).mpr (by decide)
        omega
      have h4 : padicValNat 2 4 = 2 := by
        change padicValNat 2 (2^2) = 2
        rw [padicValNat.pow,padicValNat.self (by decide : 1 < 2),mul_one]
      change padicValNat 2 (5^n-1) + 1 = padicValNat 2 6 + padicValNat 2 4 + padicValNat 2 n at hv
      rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ht),padicValNat_dvd_iff_le hn]
      omega
    · obtain ⟨k,rfl⟩ := Nat.not_even_iff_odd.mp he
      have h5 : 1 ≡ 5 [MOD 4] := by decide
      have h8 : 5 ≡ 5^(2*k+1) [MOD 8] := by
        have e := (show 1 ≡ 5^2 [MOD 8] by decide).pow k
        rw [one_pow,← pow_mul] at e
        simpa only [pow_succ,one_mul] using e.mul_right 5
      cases b with
      | zero =>
        rw [pow_zero,iff_true_intro (one_dvd _),iff_true]
        apply (Nat.modEq_iff_dvd' ht.le).mp
        change 1 ≡ 5^(2*k+1) [MOD 4]
        simpa only [one_pow] using h5.pow (2*k+1)
      | succ b =>
        have hr : ¬ 2 ^ (b+1) ∣ 2*k+1 := fun hd => by
          have := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero b)) hd
          omega
        rw [iff_false_intro hr,iff_false]
        intro hd
        have h₁ : 1 ≡ 5^(2*k+1) [MOD 8] :=
          (Nat.modEq_iff_dvd' ht.le).mpr (dvd_trans (pow_dvd_pow 2
            (show 3 ≤ 2+(b+1) by omega)) hd)
        exact (by decide : ¬ 1 ≡ 5 [MOD 8]) (h₁.trans h8.symm)
  have hs : shift p = 1 := by simp [shift,h]
  have hsub : step p - 1 = p := by simp [step,hs]
  have hv := padicValNat.pow_sub_pow (hp.out.odd_of_ne_two h) hx (by rw [hsub])
    (hp.out.coprime_iff_not_dvd.mp (coprime p)) hn
  rw [one_pow,hsub,padicValNat.self hp.out.one_lt] at hv
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ht),hv,hs,padicValNat_dvd_iff_le hn]
  omega

theorem distinct (b i j : ℕ) (hi : i < p^b) (hj : j < p^b)
    (h : step p ^ i ≡ step p ^ j [MOD p^(shift p+b)]) : i = j := by
  wlog he : i ≤ j generalizing i j
  · exact (this j i hj hi h.symm (le_of_not_ge he)).symm
  have ht : 1 ≡ step p ^ (j-i) [MOD p^(shift p+b)] := by
    apply Nat.ModEq.cancel_left_of_coprime (((coprime p).pow_left (shift p+b)).pow_right i)
    rw [mul_one,← pow_add,Nat.add_sub_of_le he]
    exact h
  by_contra hne
  have := Nat.le_of_dvd (show 0 < j-i by omega) ((order p b _).mp ht)
  omega

theorem residues (b : ℕ) :
    ∃ e : Equiv.Perm (Fin (p^b)), ∀ i, step p ^ i.val ≡
      1 + p^(shift p) * (e i).val [MOD p^(shift p+b)] := by
  have h (i : Fin (p^b)) : ∃ k : Fin (p^b),
      step p ^ i.val ≡ 1 + p^(shift p) * k.val [MOD p^(shift p+b)] := by
    have hh := (order p 0 i.val).mpr (by simp)
    have hg : 1 ≤ step p ^ i.val := Nat.one_le_pow _ _ (by unfold step; omega)
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hg).mp hh
    rw [Nat.add_zero] at hu
    have ht : step p ^ i.val = 1 + p^(shift p)*u := by rw [← hu,Nat.add_sub_of_le hg]
    refine ⟨⟨u % (p^b),Nat.mod_lt _ (pow_pos hp.out.pos _)⟩,?_⟩
    rw [ht,pow_add]
    exact ((Nat.mod_modEq _ _).symm.mul_left' _).add_left _
  choose f hf using h
  have hin : Function.Injective f := by
    intro i j he
    have h₁ := hf i
    rw [he] at h₁
    exact Fin.ext (distinct p b _ _ i.isLt j.isLt (h₁.trans (hf j).symm))
  exact ⟨Equiv.ofBijective f ⟨hin,Finite.surjective_of_injective hin⟩,hf⟩

variable {K : Type} [Field K]

theorem orthogonal (b : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ (p^(shift p+b)))
    (i t : Fin (p^b)) :
    (∑ j : Fin (p^b), (ζ^t.val / ζ^i.val) ^ (step p ^ j.val)) =
      if t = i then ((p^b : ℕ) : K) else 0 := by
  have hn := pow_pos hp.out.pos (shift p+b)
  have hz := hζ.ne_zero hn.ne'
  split
  · subst t
    simp [div_self (pow_ne_zero i.val hz)]
  rename_i hne
  let x := ζ^t.val / ζ^i.val
  have hx : x ^ (p^(shift p+b)) = 1 := by
    unfold x
    rw [div_pow,← pow_mul,← pow_mul,mul_comm t.val,mul_comm i.val,
      pow_mul,pow_mul,hζ.pow_eq_one,one_pow,one_pow,div_one]
  have hf : x ^ (p^shift p) ≠ 1 := by
    intro h
    have h' := IsPrimitiveRoot.pow hn hζ (pow_add p (shift p) b)
    unfold x at h
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hz)),← pow_mul,← pow_mul,
      mul_comm t.val,mul_comm i.val,pow_mul,pow_mul] at h
    exact hne (Fin.ext (h'.pow_inj t.isLt i.isLt h))
  obtain ⟨e,he⟩ := residues p b
  have H (j : Fin (p^b)) :
      x ^ (step p ^ j.val) = x * (x^(p^shift p))^(e j).val := by
    have hm (n : ℕ) : x ^ n = x ^ (n % p^(shift p+b)) := by
      conv_lhs => rw [← Nat.mod_add_div n (p^(shift p+b)),pow_add,pow_mul,hx,one_pow,mul_one]
    rw [← pow_mul,← pow_succ',Nat.add_comm _ 1,hm (step p ^ j.val),hm (1+_)]
    exact congrArg (fun k => x ^ k) (he j)
  change (∑ j : Fin (p^b), x ^ (step p ^ j.val)) = 0
  simp_rw [H]
  rw [← Finset.mul_sum,Equiv.sum_comp e (fun i => (x^(p^shift p))^i.val),
    Fin.sum_univ_eq_sum_range]
  have hs := geom_sum_mul (x ^ (p^shift p)) (p^b)
  rw [← pow_mul,← pow_add,hx,sub_self] at hs
  rw [(mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hf),mul_zero]

def polynomial (m : ℕ) (z : K) :=
  ∑ j ∈ Finset.range p, ∑ t ∈ Finset.range (j*m), z^t

theorem clear_factor (m : ℕ) (z : K) (h : IsPrimitiveRoot (z^m) p) :
    polynomial p m z * (1-z) = (p:K) := by
  have ht (j : ℕ) : (∑ t ∈ Finset.range (j*m), z^t) * (1-z) = 1 - (z^m)^j := by
    rw [← neg_sub z 1,mul_neg,geom_sum_mul,neg_sub,mul_comm j m,pow_mul]
  unfold polynomial
  rw [Finset.sum_mul]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,h.geom_sum_eq_zero hp.out.one_lt,sub_zero]
  simp

theorem recover_word (m : ℕ) (z v : K) (h : IsPrimitiveRoot (z^m) p) :
    -(polynomial p m z * polynomial p m (z ^ step p)) *
      ((z-1)*(1-z ^ step p)*v) = (p:K)^2*v := by
  have h' := (h.pow_iff_coprime hp.out.pos (step p)).mpr (coprime p).symm
  rw [← pow_mul,mul_comm,pow_mul] at h'
  calc
    _ = (polynomial p m z * (1-z)) *
        (polynomial p m (z ^ step p) * (1-z ^ step p)) * v := by ring
    _ = _ := by rw [clear_factor p m z h,clear_factor p m _ h',sq]

end GeneratorAction
