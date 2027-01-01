module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic of the cyclotomic permutation action
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
variable (p b : ℕ) [hp : Fact p.Prime]

def c (p : ℕ) := if p = 2 then 2 else 1
def r (p : ℕ) := 1 + p^(c p)
abbrev N (p b : ℕ) := p^b
abbrev q (p b : ℕ) := p^(b+c p)
abbrev Slot (p b : ℕ) := ZMod (q p b)
abbrev Time (p b : ℕ) := ZMod (N p b)
def w (p b : ℕ) := p^(b+c p-1)
def d (p b : ℕ) := q p b - w p b

omit hp in
theorem c_pos : 0 < c p :=
  iteInduction (fun _ => by decide) (fun _ => by decide)

omit hp in
theorem r_sub : (r p : ℤ)-1 = (p : ℤ)^c p := by
  simp [r]

omit hp in
theorem dvd_r_sub : (p : ℤ) ∣ (r p : ℤ) - 1 :=
  (r_sub p).symm ▸ dvd_pow_self _ (c_pos p).ne'

theorem not_dvd_r : ¬ (p : ℤ) ∣ (r p : ℤ) :=
  fun h => (Nat.prime_iff_prime_int.mp hp.out).not_isUnit
    (isUnit_of_dvd_one ((sub_sub_cancel (r p : ℤ) 1) ▸ dvd_sub h (dvd_r_sub p)))

theorem lift_exponent (n : ℕ) :
    emultiplicity (p : ℤ) ((r p : ℤ)^n - 1) =
      (c p : ℕ) + emultiplicity p n :=
  let h : emultiplicity (p : ℤ) ((r p : ℤ)^n - (1:ℤ)^n) =
      emultiplicity (p : ℤ) ((r p : ℤ)-1) + emultiplicity p n :=
    if he : p = 2 then by
      subst p
      simpa only [← Int.natCast_emultiplicity, Nat.cast_ofNat] using
        Int.two_pow_sub_pow' (x := r 2) (y := 1) n (by decide) (by decide)
    else Int.emultiplicity_pow_sub_pow hp.out (hp.out.odd_of_ne_two he)
      (dvd_r_sub p) (not_dvd_r p) n
  (congrArg (fun x => emultiplicity (p : ℤ) ((r p : ℤ)^n-x)) (one_pow n).symm).trans
    (h.trans (congrArg (· + emultiplicity p n)
      ((congrArg (emultiplicity (p : ℤ)) (r_sub p)).trans
        (emultiplicity_pow_self_of_prime (Nat.prime_iff_prime_int.mp hp.out) _))))

theorem valuation (j : ℕ) :
    emultiplicity (p : ℤ) ((r p : ℤ)^(p^j) - 1) = ↑(c p+j) :=
  (lift_exponent p (p^j)).trans
    ((congrArg ((c p : ℕ∞) + ·) (emultiplicity_pow_self_of_prime hp.out.prime j)).trans
      (ENat.natCast_add _ _).symm)

theorem period_int (n : ℕ) :
    (q p b : ℤ) ∣ (r p : ℤ)^n-1 ↔ N p b ∣ n := by
  rw [q,N,Nat.cast_pow,pow_dvd_iff_le_emultiplicity,lift_exponent,add_comm b,
    ENat.natCast_add,ENat.add_le_add_iff_left (ENat.natCast_ne_top _),pow_dvd_iff_le_emultiplicity]

theorem period (n : ℕ) : (r p : Slot p b)^n = 1 ↔ N p b ∣ n := by
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, sub_eq_zero] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((r p : ℤ)^n-1) (q p b)).trans (period_int p b n)

theorem period_N : (r p : Slot p b)^(N p b) = 1 :=
  (period p b _).mpr dvd_rfl

def phase {p b : ℕ} (j : Time p b) : Slot p b := (r p : Slot p b)^j.val

theorem order_r : orderOf (r p : Slot p b) = N p b :=
  Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (period_N p b))
    ((period p b _).mp (pow_orderOf_eq_one _))

theorem phase_nat (n : ℕ) : phase (n : Time p b) = (r p : Slot p b)^n := by
  rw [phase,ZMod.val_natCast,← order_r, pow_mod_orderOf]

variable {p b}

theorem phase_add (i j : Time p b) : phase (i+j) = phase i * phase j :=
  (congrArg phase ((Nat.cast_add i.val j.val).trans
    (congrArg₂ (· + ·) (ZMod.natCast_zmod_val i) (ZMod.natCast_zmod_val j))).symm).trans
    ((phase_nat p b _).trans (pow_add _ _ _))

@[simp] theorem phase_one : phase (1 : Time p b) = (r p : Slot p b) :=
  (congrArg phase (Nat.cast_one (R := Time p b)).symm).trans ((phase_nat p b 1).trans (pow_one _))

omit hp in
@[simp] theorem phase_zero : phase (0 : Time p b) = (1 : Slot p b) := by
  rw [phase,ZMod.val_zero,pow_zero]

theorem phase_inv (j : Time p b) : phase j * phase (-j) = 1 :=
  (phase_add j (-j)).symm.trans ((congrArg phase (add_neg_cancel j)).trans phase_zero)

theorem phase_inj : Function.Injective (phase (p := p) (b := b)) :=
  fun i j e => sub_eq_zero.mp <|
    let h : phase (i-j) = 1 :=
      (congrArg phase (sub_eq_add_neg i j)).trans ((phase_add _ _).trans
        ((congrArg (· * phase (-j)) e).trans (phase_inv j)))
    (ZMod.natCast_zmod_val (i-j)).symm.trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr ((period p b _).mp h))

omit hp in
theorem scale_zero (p b : ℕ) :
    (N p b : Slot p b) * (p : Slot p b)^c p = 0 := by
  rw [N, Nat.cast_pow, ← pow_add, ← Nat.cast_pow, ZMod.natCast_self]

def stretch (p b : ℕ) : Time p b →+ Slot p b :=
  let x := (p : Slot p b)^c p
  ZMod.lift (N p b) ⟨zmultiplesHom _ x,
    (natCast_zsmul x _).trans ((nsmul_eq_mul _ _).trans (scale_zero p b))⟩

omit hp in
theorem stretch_nat (n : ℕ) :
    stretch p b n = (p : Slot p b)^c p * n :=
  let x := (p : Slot p b)^c p
  (congrArg (stretch p b) (Int.cast_natCast n).symm).trans
    ((ZMod.lift_coe (N p b) ⟨zmultiplesHom _ x,
      (natCast_zsmul x _).trans ((nsmul_eq_mul _ _).trans (scale_zero p b))⟩ n).trans
        ((natCast_zsmul x n).trans ((nsmul_eq_mul _ _).trans (mul_comm _ _))))

omit hp in
theorem phase_offset (i : Time p b) : ∃ y, phase i = 1 + (p : Slot p b)^c p * y :=
  let h : (r p : Slot p b) - 1 = (p : Slot p b)^c p := by simp [r]
  (h ▸ sub_one_dvd_pow_sub_one (r p : Slot p b) i.val :
    (p : Slot p b)^c p ∣ phase i - 1).imp fun _ e => sub_eq_iff_eq_add'.mp e

theorem phase_range (x : Slot p b) :
    ∃ i : Time p b, phase i = 1 + (p : Slot p b)^c p * x :=
  let y (j : Time p b) := (phase_offset j).choose
  let f (j : Time p b) : Time p b := (y j).val
  let t (z : Time p b) := 1 + stretch p b z
  let e (j : Time p b) : phase j = t (f j) :=
    (phase_offset j).choose_spec.trans (congrArg (1 + ·)
      ((congrArg ((p : Slot p b)^c p * ·) (ZMod.natCast_zmod_val (y j)).symm).trans
        (stretch_nat _).symm))
  let hi : Function.Injective f := fun i j h => phase_inj
    ((e i).trans ((congrArg t h).trans (e j).symm))
  (Finite.surjective_of_injective hi x.val).imp fun j h =>
    (e j).trans ((congrArg t h).trans (congrArg (1 + ·)
      ((stretch_nat _).trans (congrArg ((p : Slot p b)^c p * ·) (ZMod.natCast_zmod_val x)))))

omit hp in
theorem w_mul (p b : ℕ) : w p b * p = q p b :=
  (pow_succ p (b+c p-1)).symm.trans
    (congrArg (p ^ ·) (Nat.sub_add_cancel (Nat.le_add_left_of_le (c_pos p))))

omit hp in
theorem w_killed (p b : ℕ) : (w p b : Slot p b) * p = 0 :=
  (Nat.cast_mul _ _).symm.trans
    ((congrArg (Nat.cast : ℕ → Slot p b) (w_mul p b)).trans (ZMod.natCast_self _))

theorem stretch_inj : Function.Injective (stretch p b) :=
  (injective_iff_map_eq_zero _).mpr fun i h =>
    let e : ((p : Slot p b)^c p) * ↑i.val = 0 :=
      (stretch_nat i.val).symm.trans
        ((congrArg (stretch p b) (ZMod.natCast_zmod_val i)).trans h)
    let hd : p^(c p+b) ∣ p^c p * i.val :=
      (add_comm b (c p)) ▸ ((ZMod.natCast_eq_zero_iff _ (q p b)).mp
        ((Nat.cast_mul _ _).trans
          ((congrArg (· * (i.val : Slot p b)) (Nat.cast_pow _ _)).trans e)))
    (ZMod.natCast_zmod_val i).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr
      ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos (c p))).mp
        (dvd_trans (dvd_of_eq (pow_add _ _ _).symm) hd)))

theorem divides_w {x : Slot p b} (h : x ≠ 0) : x ∣ (w p b : Slot p b) :=
  let hd := (Nat.dvd_prime_pow hp.out).mp (Nat.gcd_dvd_right x.val (q p b))
  hd.elim fun k hk =>
    let hl : k < b + c p := lt_of_le_of_ne hk.1 fun e =>
      h ((ZMod.natCast_zmod_val x).symm.trans
        ((ZMod.natCast_eq_zero_iff _ _).mpr
          (Nat.gcd_eq_right_iff_dvd.mp (hk.2.trans (congrArg (p^·) e)))))
    let hw : x.val.gcd (q p b) ∣ w p b := hk.2.symm ▸ pow_dvd_pow p (Nat.le_sub_one_of_lt hl)
    dvd_trans ((ZMod.mul_inv_eq_gcd x) ▸ dvd_mul_right x x⁻¹) (Nat.cast_dvd_cast hw)

omit hp in
theorem phase_w (j : Time p b) : phase j * w p b = w p b :=
  (phase_offset j).elim fun a ha =>
    let e : (p : Slot p b) ∣ (p : Slot p b)^c p * a :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (c_pos p).ne') a
    e.elim fun u hu => by
      rw [ha,hu,add_mul,one_mul,mul_comm (↑p * u),← mul_assoc,w_killed,zero_mul,add_zero]

theorem step_off (x : Slot p b) (h : (p : Slot p b)^c p * x ≠ 0) :
    ∃ j : Time p b, phase j * x = x + w p b :=
  (divides_w h).elim fun a ha => (phase_range a).imp fun _ hj =>
    (congrArg (· * x) hj).trans (by rw [add_mul,one_mul,mul_right_comm _ a,← ha])

theorem distinct_small (hN : 6 ≤ N p b) (i j : Fin 6) (h : i ≠ j) :
    (p : Slot p b)^c p * ((i.val : Slot p b) - j.val) ≠ 0 :=
  let hn : (i.val : Time p b) ≠ j.val :=
    fun e => h (Fin.ext ((ZMod.val_natCast_of_lt (i.isLt.trans_le hN)).symm.trans
      ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt (j.isLt.trans_le hN)))))
  let hd := (stretch_inj (p := p) (b := b)).ne hn
  ((mul_sub _ _ _).trans (congrArg₂ (· - ·) (stretch_nat i.val).symm
    (stretch_nat j.val).symm)).trans_ne (sub_ne_zero.mpr hd)

theorem w_lt (p b : ℕ) [h : Fact p.Prime] : w p b < q p b :=
  (lt_mul_of_one_lt_right (pow_pos h.out.pos _) h.out.one_lt).trans_eq (w_mul p b)

theorem w_ne (p b : ℕ) [h : Fact p.Prime] : (w p b : Slot p b) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp
    (Nat.not_dvd_of_pos_of_lt (pow_pos h.out.pos _) (w_lt p b))

omit hp in
theorem d_eq (p b : ℕ) : d p b = w p b * (p - 1) :=
  (congrArg (· - w p b) (w_mul p b).symm).trans
    ((congrArg (w p b * p - ·) (mul_one _).symm).trans (Nat.mul_sub _ _ _).symm)

theorem totient_eq (p b : ℕ) [h : Fact p.Prime] : (q p b).totient = d p b :=
  (Nat.totient_prime_pow h.out (Nat.le_add_left_of_le (c_pos p))).trans (d_eq p b).symm

theorem size_b (p : ℕ) [h : Fact p.Prime] : 6 ≤ N p 3 :=
  Nat.le_trans (show 6 ≤ 2^3 by decide) (Nat.pow_le_pow_left h.out.two_le 3)

theorem size_two : N 2 3 = 8 ∧ q 2 3 = 32 ∧ d 2 3 = 16 ∧ 6*d 2 3*(3+2) = 480 :=
  by decide

end

end TwoGenerators
