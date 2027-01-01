module

public import PrimeAxes
public import PrimeCorner

/-!
# Character separation in characteristic p^e

Lift the Frobenius congruence from characteristic p by nilpotence. A unit
exponent is inverted to first order only. The coefficient of the resulting
series is a unit because its correction is nilpotent.
-/

@[expose] public section

namespace PrimeGrid
variable {p e : ℕ} [hp : Fact p.Prime]
variable {E : Type} [CommRing E]

/-- Each application of a power vanishing in the coefficient ring doubles
the order of a principal congruence. -/
theorem raise_dvd {m : ℕ} (hm : (m : E) = 0) {z a : E} (h : z ∣ a - 1) (n : ℕ) :
    z ^ (n + 1) ∣ a ^ (m ^ n) - 1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨g,hg⟩ := IntegralGrid.binomial_remainder m (a ^ (m ^ n) - 1)
    rw [add_sub_cancel,hm,zero_mul,zero_add] at hg
    rw [pow_succ m,pow_mul,hg]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow z (show n+1+1 ≤ (n+1)*2 by omega)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd ih 2)) _

theorem frobenius_dvd (x : E) (n : ℕ) :
    (p : E) ∣ (x - 1) ^ (p ^ n) - (x ^ (p ^ n) - 1) := by
  let I := Ideal.span {(p : E)}
  let q := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = _
  rcases subsingleton_or_nontrivial (E ⧸ I) with h | h
  · exact Subsingleton.elim _ _
  have : CharP (E ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    ((map_natCast q p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton (p : E)))))
  rw [map_sub,map_pow,map_sub,map_one,map_sub,map_pow,map_one,sub_pow_char_pow,one_pow,sub_self]

theorem lift_separation {m : ℕ} (hm : (p : E)^m = 0) {d x : E}
    (n : ℕ) (h : d ∣ x ^ (p ^ n) - 1) :
    d ∣ (x - 1) ^ (p ^ n * m) := by
  let I := Ideal.span {d}
  let q := Ideal.Quotient.mk I
  have hv : q (x^(p^n)-1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have he := map_dvd q (frobenius_dvd (p := p) x n)
  rw [map_sub,hv,sub_zero] at he
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = _
  rw [pow_mul,map_pow]
  exact zero_dvd_iff.mp (by simpa only [← map_pow q,hm,map_zero] using pow_dvd_pow_of_dvd he m)

local notation "Dq" => PadicInt p
local notation "Kq" => ZMod (p ^ e)
local notation "Aq" => Series Kq

theorem unit_step {b : Bool} {f : Dq → Aq} (h : Powers f)
    (he : f 1 = 1 + vr b) (hd : ∀ a, vr b ∣ f a - 1) (u : Dqˣ) :
    f u - 1 ∣ vr b := by
  let k := (↑u⁻¹ : Dq).appr 1
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (↑u⁻¹ : Dq))
  rw [pow_one] at ha
  have hk : (u : Dq) * k + (u * a) * (p : Dq) = 1 := by
    rw [mul_assoc,← mul_add,mul_comm a,← ha,add_sub_cancel,Units.mul_inv]
  obtain ⟨w,hw⟩ := hd (u * a)
  obtain ⟨g,hg⟩ := IntegralGrid.binomial_remainder p (vr b * w)
  rw [← hw,add_sub_cancel] at hg
  have hf := h.add ((u : Dq)*k) ((u*a)*(p : Dq))
  rw [hk,he,power_mul h,power_mul h] at hf
  let V := 1 - f u ^ k * ((p : Aq)*w + vr b*w^2*g)
  have hv : IsUnit V := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    simp only [V,map_sub,map_add,map_one,map_mul,map_pow,map_natCast,vr,
      MvPowerSeries.constantCoeff_X,zero_mul,add_zero]
    apply IsNilpotent.isUnit_one_sub
    refine ⟨e,?_⟩
    rw [mul_pow,mul_pow,← Nat.cast_pow,CharP.cast_eq_zero,zero_mul,mul_zero]
  have eq : vr b * V = f u ^ k - 1 := by
    rw [hw] at hg
    dsimp only [V]
    linear_combination hf + (f u)^k * hg
  apply (hv.dvd_mul_right).mp
  rw [eq]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (f u) 1 k

omit hp in
theorem char_m (L : Aq →+* E) : ((p ^ e : ℕ) : E) = 0 := by
  have h := congrArg (L.comp (algebraMap Kq Aq)) (CharP.cast_eq_zero Kq (p^e))
  rwa [map_natCast,map_zero] at h

theorem series_sep (v : Bool) (f : Dq → Aq) (h : Powers f)
    (he : f 1 = 1 + vr v) (hd : ∀ a, vr v ∣ f a - 1) :
    ∀ a b : Dq, a ≠ b → ∃ n : ℕ, f a - f b ∣ vr v ^ n := by
  intro a b hab
  have hz := sub_ne_zero.mpr hab
  let u := PadicInt.unitCoeff hz
  let n := (a-b).valuation
  have hdif : a-b = (u : Dq) * ↑(p^n : ℕ) := by
    rw [Nat.cast_pow]
    exact PadicInt.unitCoeff_spec hz
  refine ⟨p^n*e,?_⟩
  rw [power_diff h,hdif,power_mul h,(power_unit h b).mul_right_dvd]
  exact dvd_trans (lift_separation (m := e) (p := p)
    (by rw [← Nat.cast_pow]; exact char_m (RingHom.id Aq)) n dvd_rfl)
    (pow_dvd_pow_of_dvd (unit_step h he hd u) _)

theorem dip_scale (L R : Aq →+* E) {f : Dq → Aq} (h : Powers f) (a : Dq) :
    (1 + dip L R f a) ^ (p ^ e) - 1 = dip L R f (a * ↑(p ^ e : ℕ)) := by
  have hpow := power_mul (power_ratio L R h) a (p^e)
  simp only [dip,add_sub_cancel,hpow]

theorem dip_flat (L R : Aq →+* E) {f : Dq → Aq} (hf : Powers f)
    (he : L (f 1) = R (f 1)) {x : E}
    (hd : ∀ a, x ∣ dip L R f a) : ∀ a (n : ℕ), x^n ∣ dip L R f a := by
  intro a n
  let j := e*n
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec j a)
  have ha : a - ↑(a.appr j) = b * ↑((p^e)^n : ℕ) := by
    rw [← pow_mul,Nat.cast_pow,mul_comm]
    exact hb
  have hh := power_ratio L R hf
  have hu : L (f 1) * R (f (-1)) = 1 := by rw [he,← map_mul,power_inv hf,map_one]
  have hw := power_nat hh (a.appr j)
  rw [hu,one_pow] at hw
  have hdiff := power_diff hh a (a.appr j)
  rw [ha,hw,mul_one,power_mul hh] at hdiff
  unfold dip
  rw [hdiff]
  exact dvd_trans (pow_dvd_pow x (Nat.le_succ n)) (raise_dvd (char_m L) (hd b) n)

noncomputable def qL (q : TT Kq →+* E) := q.comp (leftT Kq)
noncomputable def qR (q : TT Kq →+* E) := q.comp (rightT Kq)

omit hp in
theorem map_delta (q : TT Kq →+* E) (x : Aq) :
    q (deltaT x x) = qL q x - qR q x := map_sub q _ _

structure Axis (v : Bool) (f : Dq → Aq) : Prop where
  law : Powers f
  gen : f 1 = 1 + vr v
  dvd : ∀ a, vr v ∣ f a - 1

theorem axis_apart {v : Bool} {f : Dq → Aq} (h : Axis v f) :
    Apart (leftT Kq (vr v)) f := by
  intro i j hij
  obtain ⟨n, hn⟩ := series_sep v f h.law h.gen h.dvd i j hij
  refine ⟨n,?_⟩
  rw [← map_sub,← map_pow]
  exact map_dvd _ hn

theorem axis_vary (q : TT Kq →+* E) {v : Bool} {f : Dq → Aq} (h : Axis v f) :
    Vary q (leftT Kq (vr v)) (dip (qL q) (qR q) f) := by
  refine ⟨f,axis_apart h,fun i => ⟨qR q (f (-i)),(power_unit h.law _).map _,?_⟩⟩
  rw [map_delta,dip_delta _ _ h.law]

theorem neg_vary (q : TT Kq →+* E) {t : TT Kq} {d : Dq → E}
    (h : Vary q t d) : Vary q t (fun b => -d b) := by
  obtain ⟨f,hf,hd⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨u,hu,h⟩ := hd i
  exact ⟨-u,hu.neg,by dsimp only; rw [h,mul_neg]⟩

theorem scaled_vary (q : TT Kq →+* E) {f : Dq → Aq} (h : Axis false f) :
    Vary q (leftT Kq (vr false)*leftT Kq (vr true))
      (fun a => dip (qL q) (qR q) f (a*↑(p^e : ℕ))) := by
  refine ⟨fun a => f (a*↑(p^e : ℕ)),?_,?_⟩
  · intro i j hij
    have hn : i*↑(p^e : ℕ) ≠ j*↑(p^e : ℕ) := by
      intro he
      apply hij
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero e hp.out.ne_zero)) he
    obtain ⟨n,hv⟩ := axis_apart h _ _ hn
    exact ⟨n,by rw [mul_pow]; exact dvd_mul_of_dvd_left hv _⟩
  intro i
  refine ⟨qR q (f (-(i*↑(p^e : ℕ)))),(power_unit h.law _).map _,?_⟩
  dsimp only
  rw [dip_delta _ _ h.law,map_delta]

theorem mixed_vary (q : TT Kq →+* E) {f g : Dq → Aq}
    (h : Axis false f) (k : Axis true g) (a : Dq) :
    Vary q (leftT Kq (vr false)*leftT Kq (vr true))
      (fun b => dip (qL q) (qR q) f a - dip (qL q) (qR q) g b) := by
  refine ⟨fun b => f a * g (-b),?_,?_⟩
  · intro i j hij
    obtain ⟨n,hv⟩ := axis_apart k (-i) (-j) (neg_injective.ne hij)
    refine ⟨n,?_⟩
    rw [map_mul,map_mul,← mul_sub,mul_pow,((power_unit h.law a).map _).mul_left_dvd]
    exact dvd_mul_of_dvd_right hv _
  intro b
  refine ⟨qR q (f (-a))*qL q (g b),((power_unit h.law _).map _).mul
    ((power_unit k.law _).map _),?_⟩
  dsimp only
  rw [dip_mixed _ _ h.law k.law,map_delta]

end PrimeGrid
