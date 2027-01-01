module

public import OrderDetection

/-!
# Characters with prime-power coefficients
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct
noncomputable section
open scoped Padic
variable {p : ℕ} [hp : Fact p.Prime] {A E : Type} [CommRing A] [CommRing E]

/-- No integer relation on 1, c, a with nonzero last coefficient. -/
def Avoid (c a : ℤ_[p]) : Prop :=
  ∀ i j k : ℤ, (i : ℤ_[p]) + j * c + k * a = 0 → k = 0

theorem usual_avoid (c : ℤ_[p]) : Usual (Avoid c) := by
  let bad := fun i j k : ℤ => {a : ℤ_[p] | (i : ℤ_[p]) + j * c + k * a = 0 ∧ k ≠ 0}
  have small (i j k : ℤ) : (bad i j k).Subsingleton :=
    fun _ hx _ hy => mul_left_cancel₀ (Int.cast_ne_zero.mpr hx.2)
      (add_left_cancel (hx.1.trans hy.1.symm))
  have count : (⋃ i, ⋃ j, ⋃ k, bad i j k).Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
      Set.countable_iUnion fun k => (small i j k).countable
  exact count.mono fun a h => by_contra fun hbad =>
    h fun i j k hk => by_contra fun hn =>
      hbad (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨k, show a ∈ bad i j k from ⟨hk, hn⟩⟩⟩⟩)

theorem no_relation {c a : ℤ_[p]} (hc : Avoid 0 c) (ha : Avoid c a)
    {i j k : ℤ} (h : (i : ℤ_[p]) + j * c + k * a = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have hk := ha i j k h
  have hj : j = 0 := hc i 0 j (by simpa [hk] using h)
  simpa [hk, hj] using h

theorem many_pads : Uncountable ℤ_[p] := by
  refine ⟨fun h => ?_⟩
  have : Countable ℤ_[p] := h
  obtain ⟨a,b,hb⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : ℤ_[p] => ({a} : Set ℤ_[p])) (fun _ => isClosed_singleton) (by ext; simp)
  have e : b = a := Set.mem_singleton_iff.mp (interior_subset hb)
  subst b
  have ho : IsOpen ({a} : Set ℤ_[p]) := by
    have he : interior ({a} : Set ℤ_[p]) = {a} :=
      Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hb)
    exact he ▸ (isOpen_interior : IsOpen (interior ({a} : Set ℤ_[p])))
  have ho' := ho.preimage (continuous_const.add continuous_id : Continuous (fun x : ℤ_[p] => a + x))
  have hd : DiscreteTopology ℤ_[p] := discreteTopology_of_isOpen_singleton_zero
    (by convert ho' using 1; ext; simp)
  have : Finite ℤ_[p] := finite_of_compact_of_discrete
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  exact not_finite ℤ_[p]

structure Powers (f : ℤ_[p] → A) : Prop where
  zero : f 0 = 1
  add : ∀ a b, f (a+b) = f a * f b

variable {f : ℤ_[p] → A}

theorem power_unit (h : Powers f) (a : ℤ_[p]) : IsUnit (f a) :=
  isUnit_iff_exists_inv.mpr ⟨f (-a),by rw [← h.add,add_neg_cancel,h.zero]⟩

theorem power_mul (h : Powers f) (a : ℤ_[p]) (n : ℕ) : f (a*n) = f a ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,h.add,ih,pow_succ]

theorem power_nat (h : Powers f) (n : ℕ) : f n = f 1 ^ n := by
  simpa using power_mul h 1 n

theorem power_comap {E : Type} [CommRing E] (h : Powers f) (q : A →+* E) :
    Powers (fun a => q (f a)) :=
  ⟨by rw [h.zero,map_one],fun a b => by rw [h.add,map_mul]⟩

theorem power_diff (h : Powers f) (a b : ℤ_[p]) :
    f a - f b = (f (a-b) - 1) * f b := by
  rw [sub_mul,one_mul,← h.add,sub_add_cancel]

/-- The non-reduced coefficient case follows by testing prime ideals. -/
theorem power_radical (z : A) {e : ℕ} (h : (p : A)^e = 0) (k : ℕ) :
    ∃ n : ℕ, z^(p^k)-1 ∣ (z-1)^n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff, Ideal.radical_eq_sInf,
    Ideal.mem_sInf, Set.mem_ofPred_eq, Ideal.span_singleton_le_iff_mem]
  rintro I ⟨hi,hI⟩
  have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    ((map_natCast (Ideal.Quotient.mk I) p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hI.mem_of_pow_mem e (h ▸ I.zero_mem))))
  refine hI.mem_of_pow_mem (p^k) (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  simpa only [map_pow, map_sub, map_one, sub_pow_char_pow, one_pow] using
    Ideal.Quotient.eq_zero_iff_mem.mpr hi

theorem power_doubles {m : ℕ} (hm : (m : A) = 0) {x z : A} (h : x ∣ z - 1) :
    x^2 ∣ z^m - 1 := by
  obtain ⟨g,hg⟩ := IntegralGrid.binomial_remainder m (z-1)
  rw [add_sub_cancel, hm, zero_mul, zero_add] at hg
  exact hg.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) g

theorem step_dvd {B : Type} [CommRing B] (v : Bool)
    (f : ℤ_[p] → MvPowerSeries Bool B) (h : Powers f)
    (he : f 1 = 1 + vr B v) (hd : ∀ a, vr B v ∣ f a - 1)
    {e : ℕ} (hz : (p : MvPowerSeries Bool B)^e = 0) (u : ℤ_[p]ˣ) :
    f u - 1 ∣ vr B v := by
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec e (↑u⁻¹ : ℤ_[p]))
  have hu : (u : ℤ_[p]) * ↑((↑u⁻¹ : ℤ_[p]).appr e) =
      1 + (-(u : ℤ_[p])*b)*↑(p^e : ℕ) := by
    rw [Nat.cast_pow]
    linear_combination -(u : ℤ_[p]) * hb + u.val_inv
  have hdv := sub_dvd_pow_sub_pow (f u) 1 ((↑u⁻¹ : ℤ_[p]).appr e)
  rw [← power_mul h, hu, h.add, he, power_mul h, one_pow] at hdv
  obtain ⟨g,hg⟩ := power_doubles ((Nat.cast_pow p e).trans hz) (hd (-(u : ℤ_[p])*b))
  have hi : IsUnit (1 + (1+vr B v)*vr B v*g) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [vr])
  refine hi.dvd_mul_right.mp (dvd_trans hdv (dvd_of_eq ?_))
  linear_combination (1+vr B v) * hg

theorem series_sep {B : Type} [CommRing B] {e : ℕ}
    (hz : (p : MvPowerSeries Bool B)^e = 0) (v : Bool) (f : ℤ_[p] → MvPowerSeries Bool B) (h : Powers f)
    (he : f 1 = 1 + vr B v) (hd : ∀ a, vr B v ∣ f a - 1) :
    ∀ a b : ℤ_[p], a ≠ b → ∃ n : ℕ, f a - f b ∣ vr B v ^ n := by
  intro a b hab
  have hne := sub_ne_zero.mpr hab
  let u := PadicInt.unitCoeff hne
  let m := (a-b).valuation
  have e : a-b = (u : ℤ_[p]) * ↑(p^m : ℕ) := by
    rw [Nat.cast_pow]
    exact PadicInt.unitCoeff_spec hne
  obtain ⟨n, hn⟩ := power_radical (f u) hz m
  refine ⟨n,?_⟩
  rw [power_diff h,e,power_mul h,(power_unit h b).mul_right_dvd]
  exact hn.trans (pow_dvd_pow_of_dvd (step_dvd v f h he hd hz u) _)

theorem power_rise {m : ℕ} (hm : (m : E) = 0) {x z : E} (h : x ∣ z-1) (n : ℕ) :
    x^(n+1) ∣ z^(m^n)-1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ m, pow_mul]
    exact dvd_trans (by rw [← pow_mul]; exact pow_dvd_pow x (by omega)) (power_doubles hm ih)

noncomputable def dip (L R : A →+* E) (f : ℤ_[p] → A) (a : ℤ_[p]) : E := L (f a) * R (f (-a)) - 1

theorem power_inv {f : ℤ_[p] → A} (hf : Powers f) (a : ℤ_[p]) : f a * f (-a) = 1 := by
  rw [← hf.add,add_neg_cancel,hf.zero]

theorem power_ratio (L R : A →+* E) {f : ℤ_[p] → A} (hf : Powers f) :
    Powers (fun a => L (f a) * R (f (-a))) := by
  constructor
  · rw [neg_zero,hf.zero,map_one,map_one,mul_one]
  · intro a b
    rw [neg_add,hf.add,hf.add,map_mul,map_mul]
    ring

theorem dip_delta (L R : A →+* E) {f : ℤ_[p] → A} (hf : Powers f) (a : ℤ_[p]) :
    dip L R f a = (L (f a) - R (f a)) * R (f (-a)) := by
  rw [dip,sub_mul,← map_mul,power_inv hf,map_one]

theorem dip_mixed (L R : A →+* E) {f g : ℤ_[p] → A} (hf : Powers f) (hg : Powers g)
    (a b : ℤ_[p]) :
    dip L R f a - dip L R g b =
      (L (f a * g (-b)) - R (f a * g (-b))) * (R (f (-a)) * L (g b)) := by
  rw [dip,dip,map_mul,map_mul]
  have e₁ : L (g b) * L (g (-b)) = 1 := by rw [← map_mul,power_inv hg,map_one]
  have e₂ : R (f a) * R (f (-a)) = 1 := by rw [← map_mul,power_inv hf,map_one]
  linear_combination -(L (f a)*R (f (-a)))*e₁ + (L (g b)*R (g (-b)))*e₂

theorem power_flat {f : ℤ_[p] → E} (h : Powers f) {e : ℕ} (hz : (p:E)^e = 0)
    (he : f 1 = 1) {x : E} (hd : ∀ a, x ∣ f a - 1) :
    ∀ a (n : ℕ), x^n ∣ f a - 1 := by
  intro a n
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (e*n) a)
  have hf : f (a.appr (e*n)) = 1 := by rw [power_nat h,he,one_pow]
  have ha : a - ↑(a.appr (e*n)) = b * ↑(p^(e*n) : ℕ) := by
    rw [Nat.cast_pow,mul_comm b]
    exact hb
  have H := power_diff h a (a.appr (e*n))
  rw [ha,hf,mul_one,power_mul h,pow_mul p] at H
  rw [H]
  exact dvd_trans (pow_dvd_pow x (Nat.le_succ n))
    (power_rise ((Nat.cast_pow p e).trans hz) (hd b) n)

theorem dip_flat (L R : A →+* E) {f : ℤ_[p] → A} (hf : Powers f)
    {e : ℕ} (hz : (p:E)^e = 0) (he : L (f 1) = R (f 1)) {x : E}
    (hd : ∀ a, x ∣ dip L R f a) : ∀ a (n : ℕ), x^n ∣ dip L R f a := by
  have h₁ : L (f 1) * R (f (-1)) = 1 := by rw [he,← map_mul,power_inv hf,map_one]
  exact power_flat (power_ratio L R hf) hz h₁ hd

variable {B : Type} [CommRing B]

abbrev PS (B : Type) [CommRing B] := MvPowerSeries Bool B

noncomputable def qL (q : TT B (PS B) →+* E) := q.comp (leftT B (PS B))
noncomputable def qR (q : TT B (PS B) →+* E) := q.comp (rightT B (PS B))

theorem map_delta (q : TT B (PS B) →+* E) (x : PS B) :
    q (deltaT B x x) = qL q x - qR q x := map_sub q _ _

structure Axis (v : Bool) (f : ℤ_[p] → PS B) : Prop where
  nilp : ∃ e : ℕ, (p : PS B)^e = 0
  law : Powers f
  gen : f 1 = 1 + vr B v
  dvd : ∀ a, vr B v ∣ f a - 1

theorem axis_apart {v : Bool} {f : ℤ_[p] → PS B} (h : Axis v f) :
    Apart (leftT B (PS B) (vr B v)) f := by
  intro i j hij
  obtain ⟨_, hz⟩ := h.nilp
  obtain ⟨n, hn⟩ := series_sep hz v f h.law h.gen h.dvd i j hij
  refine ⟨n,?_⟩
  rw [← map_sub,← map_pow]
  exact map_dvd _ hn

theorem axis_vary (q : TT B (PS B) →+* E) {v : Bool} {f : ℤ_[p] → PS B} (h : Axis v f) :
    Vary q (leftT B (PS B) (vr B v)) (dip (qL q) (qR q) f) := by
  refine ⟨f,axis_apart h,fun i => ⟨qR q (f (-i)),(power_unit h.law _).map _,?_⟩⟩
  rw [map_delta,dip_delta _ _ h.law]

theorem neg_vary (q : TT B (PS B) →+* E) {t : TT B (PS B)} {d : ℤ_[p] → E}
    (h : Vary q t d) : Vary q t (fun b => -d b) := by
  obtain ⟨f,hf,hd⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨u,hu,h⟩ := hd i
  exact ⟨-u,hu.neg,by dsimp only; rw [h,mul_neg]⟩

theorem multiple_vary (m : ℕ) (hm : 0 < m) (q : TT B (PS B) →+* E) {f : ℤ_[p] → PS B} (h : Axis false f) :
    Vary q (leftT B (PS B) (vr B false)*leftT B (PS B) (vr B true))
      (fun a => dip (qL q) (qR q) f (a*m)) := by
  refine ⟨fun a => f (a*m),?_,?_⟩
  · intro i j hij
    have hn : i * (m : ℤ_[p]) ≠ j*m := fun he =>
      hij (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') he)
    obtain ⟨n,hv⟩ := axis_apart h _ _ hn
    exact ⟨n,by rw [mul_pow]; exact dvd_mul_of_dvd_left hv _⟩
  intro i
  refine ⟨qR q (f (-(i*m))),(power_unit h.law _).map _,?_⟩
  dsimp only
  rw [dip_delta _ _ h.law,map_delta]

theorem mixed_vary (q : TT B (PS B) →+* E) {f g : ℤ_[p] → PS B}
    (h : Axis false f) (k : Axis true g) (a : ℤ_[p]) :
    Vary q (leftT B (PS B) (vr B false)*leftT B (PS B) (vr B true))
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

noncomputable def J0 : Ideal (TT B (PS B)) :=
  aug (aug ⊥ (deltaT B (vr B false) (vr B false))) (deltaT B (vr B true) (vr B true))

abbrev PlaneRing (B : Type) [CommRing B] := TT B (PS B) ⧸ J0
noncomputable def planeQ : TT B (PS B) →+* (PlaneRing B) := Ideal.Quotient.mk J0
noncomputable def planeL : PS B →+* (PlaneRing B) := qL planeQ
noncomputable def planeR : PS B →+* (PlaneRing B) := qR planeQ

theorem qready : Ready (planeQ (B := B)) ⊥ := by
  have h : (⊥ : Ideal (PlaneRing B)).comap planeQ = J0 := by
    ext z
    rw [Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  unfold Ready
  rw [h]
  exact small_aug (small_aug small_bot _ _) _ _

theorem agree (b : Bool) : planeL (vr B b) = planeR (vr B b) := by
  apply sub_eq_zero.mp
  rw [planeL,planeR,← map_delta]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  cases b
  · exact le_aug _ _ (aug_mem _ _)
  · exact aug_mem _ _

noncomputable def diagTT : TT B (PS B) →+* PS B :=
  (Algebra.TensorProduct.lmul' B : TT B (PS B) →ₐ[B] PS B).toRingHom

theorem diagTT_left (x : PS B) : diagTT (leftT B (PS B) x) = x :=
  (show x * 1 = x from mul_one _)
theorem diagTT_right (x : PS B) : diagTT (rightT B (PS B) x) = x :=
  (show 1 * x = x from one_mul _)

theorem diagTT_kernel : J0 (B := B) ≤ RingHom.ker diagTT := by
  rw [J0,aug_le,aug_le]
  simp only [RingHom.mem_ker,deltaT,map_sub,diagTT_left,diagTT_right,sub_self,bot_le,
    and_self]

noncomputable def diagMap : (PlaneRing B) →+* PS B :=
  Ideal.Quotient.lift J0 diagTT (fun _ hz => diagTT_kernel hz)

theorem mu_left (x : PS B) : diagMap (planeL x) = x := diagTT_left x
theorem mu_right (x : PS B) : diagMap (planeR x) = x := diagTT_right x

theorem mu_dip {f : ℤ_[p] → PS B} (h : Powers f) (a : ℤ_[p]) : diagMap (dip planeL planeR f a) = 0 := by
  rw [dip,map_sub,map_mul,map_one,mu_left,mu_right,power_inv h,sub_self]

theorem dip_divides {v : Bool} {f : ℤ_[p] → PS B} (h : Axis v f) (a : ℤ_[p]) :
    planeL (vr B v) ∣ dip planeL planeR f a := by
  obtain ⟨u,hu⟩ := h.dvd a
  rw [dip_delta _ _ h.law]
  apply dvd_mul_of_dvd_left
  have he : f a = 1 + vr B v*u := by linear_combination hu
  rw [he,map_add,map_add,map_mul,map_mul,map_one,map_one,← agree,add_sub_add_left_eq_sub,
    ← mul_sub]
  exact dvd_mul_right _ _

theorem dip_all {v : Bool} {f : ℤ_[p] → PS B} (h : Axis v f) :
    ∀ a (n : ℕ), planeL (vr B v)^n ∣ dip planeL planeR f a := by
  obtain ⟨e, he⟩ := h.nilp
  have hz : (p : PlaneRing B)^e = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using congrArg planeL he
  exact dip_flat planeL planeR h.law hz
    (by rw [h.gen,map_add,map_add,map_one,map_one,agree]) (dip_divides h)

noncomputable def core (m : ℕ) (r l : ℤ_[p] → (PlaneRing B)) (a b c d : ℤ_[p]) : Ideal (PlaneRing B) :=
  aug (trio (r (c*m)) (r a-l b) (r c-l d)) (r (a*m))

def Good (m : ℕ) (f g : ℤ_[p] → PS B) (a b c d : ℤ_[p]) : Prop :=
  Avoid 0 c ∧ Avoid 0 d ∧ Avoid c a ∧ Avoid d b ∧
  Picks (planeL (vr B false)) (planeL (vr B true)) (dip planeL planeR f)
    (dip planeL planeR g) (fun z => dip planeL planeR f (z*m)) a b c d

theorem exists_parameters [Countable B] [IsNoetherianRing (PS B)]
    {f g : ℤ_[p] → PS B} (hf : Axis false f) (hg : Axis true g) (m : ℕ) (hm : 0 < m) :
    Often4 (Good m f g) :=
  find_picks planeQ Ideal.Quotient.mk_surjective qready
    (vr B false) (vr B true) (dip planeL planeR f) (dip planeL planeR g)
    (fun z => dip planeL planeR f (z*m))
    (axis_vary planeQ hf) (neg_vary planeQ (axis_vary planeQ hg)) (multiple_vary m hm planeQ hf)
    (mixed_vary planeQ hf hg) (Avoid 0) Avoid (usual_avoid 0) usual_avoid

theorem detect {f g : ℤ_[p] → PS B} (hf : Axis false f) (hg : Axis true g)
    {m : ℕ} {a b c d : ℤ_[p]} (hpick : Good m f g a b c d)
    (G H : PlaneRing B) (hG : dip planeL planeR f a ^ 2 * G = dip planeL planeR f (a*m))
    (hH : dip planeL planeR f c ^ 2 * H = dip planeL planeR f (c*m))
    (n : ℕ) (hn : (n : B) ≠ 0) :
    ∀ U C D F : PlaneRing B, planeL (vr B false)*U = dip planeL planeR f a →
      planeL (vr B true)*C = dip planeL planeR g b → planeL (vr B false)*D = dip planeL planeR f c →
      planeL (vr B true)*F = dip planeL planeR g d →
      (n : PlaneRing B) * (planeL (vr B false) * (U^2*F*G-D^2*C*H)) ∉
        core m (dip planeL planeR f) (dip planeL planeR g) a b c d := by
  refine use_picks (K := fun z : ℤ_[p] => dip planeL planeR f (z*m))
    (r := dip planeL planeR f) (l := dip planeL planeR g) diagMap G H (n : PlaneRing B) hG hH hpick.2.2.2.2 ?_ (mu_dip hf.law) (mu_dip hg.law)
    (dip_all hf) (dip_all hg)
  simpa only [mu_left, map_natCast] using series_gap B n hn

end

end AllOrders
