module

public import PrimeSeparation

/-!
The axis agreement quotient and six balancing equations. The same parameters detect
every nonzero residue in the coefficient ring, including multiples of the prime.
-/

@[expose] public section

namespace PrimeGrid
open PadicBalance (Usual aug trio basic_trio le_aug aug_mem aug_le)
variable {p e : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Kq" => ZMod (p ^ e)
local notation "Aq" => Series Kq

noncomputable def relations : Ideal (TT Kq) :=
  aug (aug ⊥ (deltaT (vr false) (vr false))) (deltaT (vr true) (vr true))

local notation "J0" => relations (p := p) (e := e)
def Chart := TT Kq ⧸ J0
local notation "E2" => Chart (p := p) (e := e)
noncomputable instance : CommRing E2 := by unfold Chart; infer_instance
noncomputable def projectSeries : TT Kq →+* E2 := by unfold Chart; exact Ideal.Quotient.mk J0
local notation "π2" => projectSeries (p := p) (e := e)
noncomputable def inclL : Aq →+* E2 := qL (E := E2) π2
local notation "L2" => inclL (p := p) (e := e)
noncomputable def inclR : Aq →+* E2 := qR (E := E2) π2
local notation "R2" => inclR (p := p) (e := e)

omit hp in
theorem qready : Ready (E := E2) π2 ⊥ := by
  have h : (⊥ : Ideal E2).comap π2 = J0 := by
    ext z
    rw [Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem (I := J0)
  unfold Ready
  rw [h]
  exact small_aug (small_aug small_bot _ _) _ _

omit hp in
theorem agree (b : Bool) : L2 (vr b) = R2 (vr b) := by
  apply sub_eq_zero.mp
  rw [inclL,inclR,← map_delta]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J0)).mpr
  cases b
  · exact le_aug _ _ (aug_mem _ _)
  · exact aug_mem _ _

noncomputable def diagonal : TT Kq →+* Aq :=
  (Algebra.TensorProduct.lmul' Kq : TT Kq →ₐ[Kq] Aq).toRingHom

local notation "mult2" => diagonal (p := p) (e := e)
omit hp in
theorem mult2_left (x : Aq) : mult2 (leftT Kq x) = x :=
  (show x * 1 = x from mul_one _)
omit hp in
theorem mult2_right (x : Aq) : mult2 (rightT Kq x) = x :=
  (show 1 * x = x from one_mul _)

omit hp in
theorem mult2_kernel : J0 ≤ RingHom.ker mult2 := by
  rw [relations,aug_le,aug_le]
  simp only [RingHom.mem_ker,deltaT,map_sub,mult2_left,mult2_right,sub_self,bot_le,
    and_self]

noncomputable def multiply : E2 →+* Aq :=
  Ideal.Quotient.lift J0 mult2 (fun _ hz => mult2_kernel hz)

local notation "mu2" => multiply (p := p) (e := e)
omit hp in
theorem mu_left (x : Aq) : mu2 (L2 x) = x := mult2_left x
omit hp in
theorem mu_right (x : Aq) : mu2 (R2 x) = x := mult2_right x

theorem mu_dip {f : Dq → Aq} (h : Powers f) (a : Dq) : mu2 (dip L2 R2 f a) = 0 := by
  rw [dip,map_sub,map_mul,map_one,mu_left,mu_right,power_inv h,sub_self]

theorem dip_divides {v : Bool} {f : Dq → Aq} (h : Axis v f) (a : Dq) :
    L2 (vr v) ∣ dip L2 R2 f a := by
  obtain ⟨u,hu⟩ := h.dvd a
  rw [dip_delta _ _ h.law]
  refine dvd_mul_of_dvd_left (α := E2) ?_ _
  have he : f a = 1 + vr v*u := by linear_combination hu
  rw [he,map_add,map_add,map_mul,map_mul,map_one,map_one,← agree,add_sub_add_left_eq_sub,
    ← mul_sub (L2 (vr v)) (L2 u) (R2 u)]
  exact dvd_mul_right (L2 (vr v)) _

theorem dip_all {v : Bool} {f : Dq → Aq} (h : Axis v f) :
    ∀ a (n : ℕ), L2 (vr v)^n ∣ dip L2 R2 f a := by
  exact dip_flat (E := E2) L2 R2 h.law
    (by rw [h.gen,map_add,map_add,map_one,map_one,agree (p := p) (e := e)]) (dip_divides h)
local notation "ordq" => (p ^ e : ℕ)

noncomputable def core (r l : Dq → E2) (a b c d : Dq) : Ideal E2 :=
  aug (trio (r (c*(ordq : Dq))) (r a-l b) (r c-l d)) (r (a*(ordq : Dq)))

def Good (f g : Dq → Aq) (a b c d : Dq) : Prop :=
  Avoid 0 c ∧ Avoid 0 d ∧ Avoid c a ∧ Avoid d b ∧
  Picks (L2 (vr false)) (L2 (vr true)) (dip L2 R2 f) (dip L2 R2 g)
    (fun i => dip L2 R2 f (i*(ordq:Dq))) a b c d

theorem generic_good {f g : Dq → Aq} (hf : Axis false f) (hg : Axis true g) :
    Usual (fun c => Usual (fun d => Usual (fun a => Usual (fun b => Good f g a b c d)))) := by
  refine generic_picks (ι := Dq) (K := Kq) (E := E2) π2
    (Ideal.Quotient.mk_surjective (I := relations (p := p) (e := e))) (qready (p := p) (e := e))
    (vr false) (vr true) (dip L2 R2 f) (dip L2 R2 g) (fun i => dip L2 R2 f (i*(ordq:Dq)))
    ?_ ?_ ?_ ?_ (Avoid 0) Avoid (usual_avoid 0) usual_avoid
  · exact axis_vary π2 hf
  · exact neg_vary π2 (axis_vary π2 hg)
  · exact scaled_vary (p := p) (e := e) π2 hf
  · exact mixed_vary π2 hf hg

set_option maxHeartbeats 600000 in
theorem detect {f g : Dq → Aq} (hf : Axis false f) (hg : Axis true g)
    {a b c d : Dq} (hgood : Good f g a b c d) :
      ∀ (t : ℕ), 0 < t → t < ordq →
      ∀ u v : E2, (dip L2 R2 f a)^2*u = dip L2 R2 f (a*(ordq : Dq)) →
      (dip L2 R2 f c)^2*v = dip L2 R2 f (c*(ordq : Dq)) →
      ∀ B C D F : E2, L2 (vr false)*B = dip L2 R2 f a →
      L2 (vr true)*C = dip L2 R2 g b → L2 (vr false)*D = dip L2 R2 f c →
      L2 (vr true)*F = dip L2 R2 g d →
      (t : E2) * L2 (vr false) * (B^2*F*u-D^2*C*v) ∉
        core (dip L2 R2 f) (dip L2 R2 g) a b c d := by
  obtain ⟨_,_,_,_,h⟩ := hgood
  intro t ht hn u v hu hv
  have gg : Gap (mu2 (L2 (vr false))) (mu2 (L2 (vr true))) (mu2 (t : E2)) := by
    rw [mu_left,mu_left,map_natCast mu2]
    exact series_gap _ (fun hzero => hn.not_ge (Nat.le_of_dvd ht
      ((ZMod.natCast_eq_zero_iff t ordq).mp hzero)))
  exact use_picks (E := E2) mu2 h u v t gg hu hv (mu_dip hf.law) (mu_dip hg.law)
    (dip_all hf) (dip_all hg)

variable {S E : Type} [CommRing S] [CommRing E]

def Binds (m : ℕ) {T : Type} (L R : S → T) (f g : Dq → S) (a b c d : Dq) : Prop :=
  L (f 1) = R (f 1) ∧ L (g 1) = R (g 1) ∧
  L (f (a*(m : Dq))) = R (f (a*(m : Dq))) ∧ L (f (c*(m : Dq))) = R (f (c*(m : Dq))) ∧
  L (f a * g (-b)) = R (f a * g (-b)) ∧ L (f c * g (-d)) = R (f c * g (-d))

theorem dip_zero_eq {A : Type} [CommRing A] (L R : A →+* E)
    {f : Dq → A} (hf : Powers f) (a : Dq) (I : Ideal E) (hd : dip L R f a ∈ I) :
    (Ideal.Quotient.mk I) (L (f a)) = (Ideal.Quotient.mk I) (R (f a)) := by
  rw [Ideal.Quotient.eq]
  rw [dip_delta L R hf] at hd
  have h := I.mul_mem_right (R (f a)) hd
  rw [mul_assoc,mul_comm (R (f (-a))),← map_mul,power_inv hf,map_one,mul_one] at h
  exact h

theorem dip_mixed_eq {A : Type} [CommRing A] (L R : A →+* E)
    {f g : Dq → A} (hf : Powers f) (hg : Powers g) (a b : Dq) (I : Ideal E)
    (hd : dip L R f a - dip L R g b ∈ I) :
    (Ideal.Quotient.mk I) (L (f a * g (-b))) = (Ideal.Quotient.mk I) (R (f a * g (-b))) := by
  rw [Ideal.Quotient.eq]
  rw [dip_mixed L R hf hg] at hd
  have hu := ((power_unit hf (-a)).map R).mul ((power_unit hg b).map L)
  exact I.mem_of_dvd (hu.mul_right_dvd.mpr dvd_rfl) hd

theorem core_binds {f g : Dq → Aq} (hf : Axis false f) (hg : Axis true g)
    (a b c d : Dq) :
    let I : Ideal E2 := core (p := p) (e := e) (dip (E := E2) L2 R2 f) (dip (E := E2) L2 R2 g) a b c d
    Binds ordq ((Ideal.Quotient.mk I).comp L2) ((Ideal.Quotient.mk I).comp R2) f g a b c d := by
  intro I
  obtain ⟨hH,ha,hc⟩ := basic_trio (dip (E := E2) L2 R2 f (c*(ordq : Dq)))
    (dip (E := E2) L2 R2 f a - dip (E := E2) L2 R2 g b) (dip (E := E2) L2 R2 f c - dip (E := E2) L2 R2 g d)
  refine ⟨?_,?_,dip_zero_eq L2 R2 hf.law _ I ?_,dip_zero_eq L2 R2 hf.law _ I ?_,
    dip_mixed_eq L2 R2 hf.law hg.law _ _ I (le_aug _ _ ha),
    dip_mixed_eq L2 R2 hf.law hg.law _ _ I (le_aug _ _ hc)⟩
  · simp only [RingHom.comp_apply,hf.gen,map_add,map_one,agree]
  · simp only [RingHom.comp_apply,hg.gen,map_add,map_one,agree]
  · exact aug_mem _ _
  · exact le_aug _ _ hH

theorem reduce_axis {f : Dq → S} (hf : IntegralAxis f) (ρ : S →+* Aq)
    {v : Bool} (e : ρ (f 1) = 1 + vr v) : Axis v (fun a => ρ (f a)) := by
  refine ⟨power_comap hf.law ρ,e,fun a => ?_⟩
  have h := map_dvd ρ (hf.divides a)
  rw [map_sub,map_sub,map_one,e,add_sub_cancel_left] at h
  exact h

variable [Algebra (PadicInt p) S]

theorem agree_base (L R : S →+* E) (hz : (↑ordq:E) = 0) :
    ∀ d : Dq, L (algebraMap Dq S d) = R (algebraMap Dq S d) := by
  intro d
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec e d)
  have hd : d = (↑ordq:Dq)*a + ↑(d.appr e) := by
    rw [← sub_eq_iff_eq_add]
    rw [Nat.cast_pow,ha]
  have hL : L (algebraMap Dq S d) = ↑(d.appr e) := by
    nth_rw 1 [hd]
    rw [map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
    simp only [map_natCast,hz,zero_mul,zero_add]
  have hR : R (algebraMap Dq S d) = ↑(d.appr e) := by
    nth_rw 1 [hd]
    rw [map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
    simp only [map_natCast,hz,zero_mul,zero_add]
  exact hL.trans hR.symm

end PrimeGrid
