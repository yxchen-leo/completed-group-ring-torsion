module

public import CharacterEvaluation

/-!
# Integral tensors and their reductions
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct
noncomputable section
open OMA.S_mo_300445 Topology Filter
open scoped Padic TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]
variable {S E : Type} [CommRing S] [Algebra ℤ_[p] S] [CommRing E] {B : Type} [CommRing B]

noncomputable def lf (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [Algebra ℤ_[p] S] : S →+* S ⊗[ℤ_[p]] S :=
  (Algebra.TensorProduct.includeLeft : S →ₐ[ℤ_[p]] S ⊗[ℤ_[p]] S).toRingHom
noncomputable def rt (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [Algebra ℤ_[p] S] : S →+* S ⊗[ℤ_[p]] S :=
  (Algebra.TensorProduct.includeRight : S →ₐ[ℤ_[p]] S ⊗[ℤ_[p]] S).toRingHom

theorem tensor_map_exists (L R : S →+* E)
    (h : ∀ d : ℤ_[p], L (algebraMap ℤ_[p] S d) = R (algebraMap ℤ_[p] S d)) :
    ∃ F : S ⊗[ℤ_[p]] S →+* E, F.comp (lf p S) = L ∧ F.comp (rt p S) = R := by
  let := (L.comp (algebraMap ℤ_[p] S)).toAlgebra
  let l : S →ₐ[ℤ_[p]] E := { L with commutes' := fun d => rfl }
  let r : S →ₐ[ℤ_[p]] E := { R with commutes' := fun d => (h d).symm }
  refine ⟨(Algebra.TensorProduct.lift l r (fun x y => Commute.all _ _)).toRingHom,?_,?_⟩
  · apply RingHom.ext
    intro x
    change l x * r 1 = L x
    rw [map_one,mul_one]
    rfl
  · apply RingHom.ext
    intro x
    change l 1 * r x = R x
    rw [map_one,one_mul]
    rfl

theorem agree_base (L R : S →+* E) {e : ℕ} (hz : (p:E)^e = 0) :
    ∀ d : ℤ_[p], L (algebraMap ℤ_[p] S d) = R (algebraMap ℤ_[p] S d) := by
  intro d
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec e d)
  have hd : d = (p:ℤ_[p])^e*a + ↑(d.appr e) := by
    rw [← sub_eq_iff_eq_add]
    exact ha
  have hL : L (algebraMap ℤ_[p] S d) = ↑(d.appr e) := by
    nth_rw 1 [hd]
    rw [map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
    simp only [map_pow,map_natCast,hz,zero_mul,zero_add]
  have hR : R (algebraMap ℤ_[p] S d) = ↑(d.appr e) := by
    nth_rw 1 [hd]
    rw [map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
    simp only [map_pow,map_natCast,hz,zero_mul,zero_add]
  exact hL.trans hR.symm

noncomputable def bar (f : ℤ_[p] → S) (a : ℤ_[p]) (u : S) : S ⊗[ℤ_[p]] S :=
  (lf p S u - rt p S u) * rt p S (f (-a))

def Binds (m : ℕ) {T : Type} (L R : S → T) (f g : ℤ_[p] → S) (a b c d : ℤ_[p]) : Prop :=
  L (f 1) = R (f 1) ∧ L (g 1) = R (g 1) ∧
  L (f (a*(m : ℤ_[p]))) = R (f (a*(m : ℤ_[p]))) ∧ L (f (c*(m : ℤ_[p]))) = R (f (c*(m : ℤ_[p]))) ∧
  L (f a * g (-b)) = R (f a * g (-b)) ∧ L (f c * g (-d)) = R (f c * g (-d))

theorem dip_zero_eq {A : Type} [CommRing A] (L R : A →+* E)
    {f : ℤ_[p] → A} (hf : Powers f) (a : ℤ_[p]) (I : Ideal E) (hd : dip L R f a ∈ I) :
    (Ideal.Quotient.mk I) (L (f a)) = (Ideal.Quotient.mk I) (R (f a)) := by
  rw [Ideal.Quotient.eq]
  rw [dip_delta L R hf] at hd
  have h := I.mul_mem_right (R (f a)) hd
  rw [mul_assoc,mul_comm (R (f (-a))),← map_mul,power_inv hf,map_one,mul_one] at h
  exact h

theorem dip_mixed_eq {A : Type} [CommRing A] (L R : A →+* E)
    {f g : ℤ_[p] → A} (hf : Powers f) (hg : Powers g) (a b : ℤ_[p]) (I : Ideal E)
    (hd : dip L R f a - dip L R g b ∈ I) :
    (Ideal.Quotient.mk I) (L (f a * g (-b))) = (Ideal.Quotient.mk I) (R (f a * g (-b))) := by
  rw [Ideal.Quotient.eq]
  rw [dip_mixed L R hf hg] at hd
  have hu := ((power_unit hf (-a)).map R).mul ((power_unit hg b).map L)
  exact I.mem_of_dvd (hu.mul_right_dvd.mpr dvd_rfl) hd

omit [Algebra ℤ_[p] S] in
theorem binds_of_dips (L R : S →+* E) (m : ℕ) {f g : ℤ_[p] → S} (hf : Powers f) (hg : Powers g)
    (hx : L (f 1) = R (f 1)) (hy : L (g 1) = R (g 1))
    (a b c d : ℤ_[p]) :
    let I := aug (trio (dip L R f (c*m)) (dip L R f a - dip L R g b)
      (dip L R f c - dip L R g d)) (dip L R f (a*m))
    Binds m ((Ideal.Quotient.mk I).comp L) ((Ideal.Quotient.mk I).comp R) f g a b c d := by
  intro I
  obtain ⟨hH,ha,hc⟩ := basic_trio (dip L R f (c*(m : ℤ_[p])))
    (dip L R f a - dip L R g b) (dip L R f c - dip L R g d)
  unfold Binds
  refine ⟨?_,?_,dip_zero_eq L R hf (a*m) I ?_,dip_zero_eq L R hf (c*m) I ?_,
    dip_mixed_eq L R hf hg a b I (le_aug _ _ ha),
    dip_mixed_eq L R hf hg c d I (le_aug _ _ hc)⟩
  · simp only [RingHom.comp_apply,hx]
  · simp only [RingHom.comp_apply,hy]
  · exact aug_mem _ _
  · exact le_aug _ _ hH

set_option maxHeartbeats 600000 in
theorem core_binds (m : ℕ) {f g : ℤ_[p] → PS B} (hf : Axis false f) (hg : Axis true g)
    (a b c d : ℤ_[p]) :
    let I := core m (dip planeL planeR f) (dip planeL planeR g) a b c d
    Binds m ((Ideal.Quotient.mk I).comp planeL) ((Ideal.Quotient.mk I).comp planeR) f g a b c d := by
  refine @binds_of_dips p hp (PS B) (PlaneRing B) _ _ planeL planeR m f g hf.law hg.law ?_ ?_ a b c d
  all_goals simp only [hf.gen, hg.gen, map_add, map_one, agree]

theorem jet_agreement (x : S) (n : ℕ) (c : ℕ → ℤ_[p]) (F : S ⊗[ℤ_[p]] S →+* E)
    (h : F (lf p S x) = F (rt p S x)) :
    F (lf p S (cutJet x n c)) = F (rt p S (cutJet x n c)) := by
  have hs : ∀ z : ℤ_[p], lf p S (algebraMap ℤ_[p] S z) = rt p S (algebraMap ℤ_[p] S z) := by
    intro z
    exact ((Algebra.TensorProduct.includeLeft : S →ₐ[ℤ_[p]] S ⊗[ℤ_[p]] S).commutes z).trans
      ((Algebra.TensorProduct.includeRight : S →ₐ[ℤ_[p]] S ⊗[ℤ_[p]] S).commutes z).symm
  simp only [cutJet,Algebra.smul_def,map_sum,map_mul,map_pow,hs,h]

theorem eval_jet {f : ℤ_[p] → S} (hf : Powers f) {a : ℤ_[p]} {u : S}
    {n : ℕ} {c : ℕ → ℤ_[p]}
    (hd : f a - cutJet (f 1-1) n c = (f 1-1)^n*u) (F : S ⊗[ℤ_[p]] S →+* E)
    (h : F (lf p S (f 1)) = F (rt p S (f 1))) :
    F (lf p S (f 1-1))^n * F (bar f a u) = dip (F.comp (lf p S)) (F.comp (rt p S)) f a := by
  rw [dip_delta _ _ hf,bar,map_mul F,map_sub F]
  have hx : F (lf p S (f 1-1)) = F (rt p S (f 1-1)) := by
    simp only [map_sub,map_one,h]
  have hj := jet_agreement _ n c F hx
  have e : F (lf p S (f 1-1))^n * (F (lf p S u) - F (rt p S u)) =
      F (lf p S (f a)) - F (rt p S (f a)) := by
    have hfa := sub_eq_iff_eq_add.mp hd
    rw [hfa]
    simp only [map_add,map_mul,map_pow,hx,hj]
    ring
  rw [← mul_assoc,e]
  rfl

theorem eval_jet_map {f : ℤ_[p] → S} (hf : Powers f) {a : ℤ_[p]} {u : S}
    {n : ℕ} {c : ℕ → ℤ_[p]}
    (hd : f a - cutJet (f 1-1) (n+1) c = (f 1-1)^(n+1)*u)
    (ρ : S →+* PS B) (F : S ⊗[ℤ_[p]] S →+* (PlaneRing B))
    (hL : F.comp (lf p S) = planeL.comp ρ) (hR : F.comp (rt p S) = planeR.comp ρ)
    {v : Bool} (h : ρ (f 1) = 1 + vr B v) :
    planeL (vr B v)*(planeL (vr B v)^n * F (bar f a u)) = dip planeL planeR (fun w => ρ (f w)) a := by
  have h₁ : ∀ s, F (lf p S s) = planeL (ρ s) := DFunLike.congr_fun hL
  have h₂ : ∀ s, F (rt p S s) = planeR (ρ s) := DFunLike.congr_fun hR
  have h₀ : F (lf p S (f 1)) = F (rt p S (f 1)) := by
    rw [h₁,h₂,h,map_add,map_add,map_one,map_one,agree]
  have he := eval_jet hf hd F h₀
  rw [hL,hR,h₁,map_sub,map_one,h,add_sub_cancel_left,pow_succ',mul_assoc] at he
  exact he

theorem dip_multiple {T : Type} [CommRing T] (L R : T →+* E)
    {f : ℤ_[p] → T} (hf : Powers f) (a : ℤ_[p]) (m : ℕ) :
    dip L R f (a*m) = (1 + dip L R f a)^m - 1 := by
  rw [dip, dip, add_sub_cancel, ← power_mul (power_ratio L R hf) a m]

/-- Integral polynomial remaining after removal of the constant and linear terms. -/
def factor (z : E) : ℕ → E
  | 0 => 0
  | n+1 => factor z n * (1+z) + n

theorem factor_spec (z : E) (m : ℕ) :
    (1+z)^m - 1 = (m : E)*z + z^2 * factor z m := by
  induction m with
  | zero => simp [factor]
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, factor]
    linear_combination (1 + z) * ih

theorem map_factor {T : Type} [CommRing T] (F : T →+* E) (z : T) (m : ℕ) :
    F (factor z m) = factor (F z) m := by
  induction m with
  | zero => exact map_zero _
  | succ m ih => simp only [factor, map_add, map_mul, map_one, map_natCast, ih]

theorem map_dip {T U : Type} [CommRing T] [CommRing U] (L R : T →+* U) (F : U →+* E)
    (f : ℤ_[p] → T) (a : ℤ_[p]) :
    F (dip L R f a) = dip (F.comp L) (F.comp R) f a := by
  simp only [dip, map_sub, map_mul, map_one, RingHom.comp_apply]

theorem dip_factor {T : Type} [CommRing T] (L R : T →+* E)
    {f : ℤ_[p] → T} (hf : Powers f) (a : ℤ_[p]) (m : ℕ) :
    (m : E) * dip L R f a + dip L R f a ^ 2 * factor (dip L R f a) m = dip L R f (a*m) :=
  (factor_spec (dip L R f a) m).symm.trans (dip_multiple L R hf a m).symm

noncomputable def grid_term (m : ℕ) (f g : ℤ_[p] → S) (a b c d : ℤ_[p]) (i : ℕ) (u v w z : S) : S ⊗[ℤ_[p]] S :=
  lf p S (f 1-1)^(i+1) * (bar f a u ^ 2 * bar g d z * factor (dip (lf p S) (rt p S) f a) m -
     bar f c w ^ 2 * bar g b v * factor (dip (lf p S) (rt p S) f c) m)

theorem grid_vanish (m : ℕ) (f g : ℤ_[p] → S) (hf : Powers f) (hg : Powers g)
    (a b c d : ℤ_[p]) (i j : ℕ) (u v w z : S) {coeffA q r s : ℕ → ℤ_[p]}
    (hu : f a-cutJet (f 1-1) (i+1) coeffA = (f 1-1)^(i+1)*u)
    (hv : g b-cutJet (g 1-1) (j+1) q = (g 1-1)^(j+1)*v)
    (hw : f c-cutJet (f 1-1) (i+1) r = (f 1-1)^(i+1)*w)
    (hz : g d-cutJet (g 1-1) (j+1) s = (g 1-1)^(j+1)*z)
    (F : S ⊗[ℤ_[p]] S →+* E)
    (hb : Binds m (F.comp (lf p S)) (F.comp (rt p S)) f g a b c d) :
    let t := F (grid_term m f g a b c d i u v w z)
    F (lf p S (f 1-1))^(i+1)*t = 0 ∧ F (lf p S (g 1-1))^(j+1)*t = 0 ∧ (m:E)*t = 0 := by
  obtain ⟨h₁,h₂,ha,hc,hab,hcd⟩ := hb
  simp only [grid_term, map_mul F, map_pow F, map_sub F, map_factor, map_dip]
  apply IntegralGrid.annihilation _ (F (lf p S (g 1-1))^(j+1))
  · rw [← sub_eq_zero,eval_jet hf hu F h₁,eval_jet hg hv F h₂,dip_mixed _ _ hf hg,hab,sub_self,zero_mul]
  · rw [← sub_eq_zero,eval_jet hf hw F h₁,eval_jet hg hz F h₂,dip_mixed _ _ hf hg,hcd,sub_self,zero_mul]
  · rw [eval_jet hf hu F h₁, dip_factor _ _ hf, dip_delta _ _ hf, ha, sub_self, zero_mul]
  · rw [eval_jet hf hw F h₁, dip_factor _ _ hf, dip_delta _ _ hf, hc, sub_self, zero_mul]

theorem grid_factor (x y U C D F G H : E) (i j : ℕ) :
    x^i*y^j * (x^(i+1) * (U^2*F*G-D^2*C*H)) =
    x * ((x^i*U)^2 * (y^j*F)*G-(x^i*D)^2 * (y^j*C)*H) := by ring

theorem plane_cast {m : ℕ} (hm : (m:B) = 0) : (m : PlaneRing B) = 0 := by
  simpa only [map_natCast, map_zero] using
    congrArg (planeL.comp (algebraMap B (PS B))) hm

theorem mod_factor {m : ℕ} (hm : (m:B) = 0) {f : ℤ_[p] → PS B} (hf : Powers f)
    (a : ℤ_[p]) :
    dip planeL planeR f a ^ 2 * factor (dip planeL planeR f a) m =
      dip planeL planeR f (a*m) := by
  simpa only [plane_cast hm, zero_mul, zero_add] using dip_factor planeL planeR hf a m

set_option maxHeartbeats 620000 in
theorem grid_survives {m e : ℕ} (hm : (m:B) = 0) (hpB : (p : B)^e = 0)
    {a b c d : ℤ_[p]} {f g : ℤ_[p] → S} (hf : IntegralAxis f) (hg : IntegralAxis g)
    (jf : JetAxis f) (jg : JetAxis g) (ρ : S →+* PS B)
    (he : ρ (f 1) = 1 + vr B false) (hk : ρ (g 1) = 1 + vr B true)
    (hf' : Axis false (fun z => ρ (f z))) (hg' : Axis true (fun z => ρ (g z)))
    (hpick : Good m (fun z => ρ (f z)) (fun z => ρ (g z)) a b c d) :
    ∃ (I : Ideal (PlaneRing B)) (P : S ⊗[ℤ_[p]] S →+* ((PlaneRing B) ⧸ I)),
      Binds m (P.comp (lf p S)) (P.comp (rt p S)) f g a b c d ∧
      ∀ i j : ℕ, ∃ z : S ⊗[ℤ_[p]] S,
        (∀ n : ℕ, (n:B) ≠ 0 → P (n • (lf p S (f 1-1)^i * lf p S (g 1-1)^j * z)) ≠ 0) ∧
        (∀ (U : Type) [CommRing U] (F : S ⊗[ℤ_[p]] S →+* U),
          Binds m (F.comp (lf p S)) (F.comp (rt p S)) f g a b c d →
          F (lf p S (f 1-1))^(i+1)*F z = 0 ∧
            F (lf p S (g 1-1))^(j+1)*F z = 0 ∧ (m:U)*F z = 0) := by
  have hz : (p : PlaneRing B)^e = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using
      congrArg (planeL.comp (algebraMap B (PS B))) hpB
  obtain ⟨P,hL,hR⟩ := tensor_map_exists (planeL.comp ρ) (planeR.comp ρ)
    (agree_base _ _ hz)
  let I := core m (dip planeL planeR (fun i => ρ (f i))) (dip planeL planeR (fun i => ρ (g i))) a b c d
  let Q := Ideal.Quotient.mk I
  refine ⟨I,Q.comp P,?_,?_⟩
  · rw [RingHom.comp_assoc,RingHom.comp_assoc,hL,hR]
    have h := core_binds m hf' hg' a b c d
    simp only [Binds,RingHom.comp_apply,map_mul] at h ⊢
    exact h
  intro i j
  obtain ⟨u₀,u,hu⟩ := jf a (i+1)
  obtain ⟨q,v,hv⟩ := jg b (j+1)
  obtain ⟨r,w,hw⟩ := jf c (i+1)
  obtain ⟨s,z,hz⟩ := jg d (j+1)
  refine ⟨grid_term m f g a b c d i u v w z,?_,?_⟩
  · intro n hn
    rw [RingHom.comp_apply]
    apply mt Ideal.Quotient.eq_zero_iff_mem.mp
    have ex : P (lf p S (f 1-1)) = planeL (vr B false) := by
      change P.comp (lf p S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,he,add_sub_cancel_left]
    have ey : P (lf p S (g 1-1)) = planeL (vr B true) := by
      change P.comp (lf p S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,hk,add_sub_cancel_left]
    simp only [grid_term, map_natCast P, nsmul_eq_mul, map_mul P, map_sub P, map_pow P, ex, ey,
      map_factor, map_dip, hL, hR]
    rw [grid_factor]
    exact detect hf' hg' hpick _ _ (mod_factor hm hf'.law a) (mod_factor hm hf'.law c) n hn _ _ _ _ (eval_jet_map hf.law hu ρ P hL hR he)
      (eval_jet_map hg.law hv ρ P hL hR hk) (eval_jet_map hf.law hw ρ P hL hR he)
      (eval_jet_map hg.law hz ρ P hL hR hk)
  · intro U _ F h
    exact grid_vanish m f g hf.law hg.law a b c d i j u v w z hu hv hw hz F h

/-- The division choices may vary with the indices. It suffices to
detect the appropriate shift of each entry. -/
theorem direct_sum_shifts {E : Type} [CommRing E] (m : ℕ) (hm : 1 < m) (x y : E) (z : ℕ × ℕ → E)
    (h₀ : ∀ t, m • z t = 0)
    (hx : ∀ i j, x ^ (i+1) * z (i,j) = 0)
    (hy : ∀ i j, y ^ (j+1) * z (i,j) = 0)
    (hc : ∀ i j (c : ℕ), 0 < c → c < m →
      ∀ w, c • (x ^ i * y ^ j * z (i,j)) ≠ m • w) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ E,
      (∀ t, f (Finsupp.single t 1) = z t) ∧ Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w : E, f u ≠ m • w := by
  let g (t : ℕ × ℕ) : ZMod m →+ E :=
    ZMod.lift m ⟨zmultiplesHom E (z t), by
      simpa only [zmultiplesHom_apply, natCast_zsmul] using h₀ t⟩
  have : NeZero m := ⟨(lt_trans Nat.zero_lt_one hm).ne'⟩
  have eval (t : ℕ × ℕ) (c : ZMod m) : g t c = c.val • z t := by
    have hn : ((c.val : ℤ) : ZMod m) = c :=
      (Int.cast_natCast c.val).trans (ZMod.natCast_zmod_val c)
    conv_lhs => rw [← hn]
    simp only [g, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
  have hi (u : (ℕ × ℕ) →₀ ZMod m) (hu : u ≠ 0) (w : E) :
      Finsupp.liftAddHom g u ≠ m • w := by
    obtain ⟨⟨i,j⟩, hmem, hmax⟩ := u.support.exists_max_image (fun t => t.1 + t.2)
      (Finsupp.support_nonempty_iff.mpr hu)
    intro he
    have h := congrArg (fun e : E => x ^ i * y ^ j * e) he
    simp only [Finsupp.liftAddHom_apply, Finsupp.sum, eval, Finset.mul_sum, mul_smul_comm] at h
    rw [Finset.sum_eq_single_of_mem (i,j) hmem] at h
    · exact hc i j _ (ZMod.val_pos.mpr (Finsupp.mem_support_iff.mp hmem)) (ZMod.val_lt _) _ h
    rintro ⟨a,b⟩ hab hne
    have hle : a + b ≤ i + j := hmax _ hab
    by_cases ha : a < i
    · rw [mul_comm (x ^ i), mul_assoc, PadicBalance.grid_shift (hx a b) ha, mul_zero, smul_zero]
    have hdiff : ¬(a = i ∧ b = j) := fun h => hne (Prod.ext h.1 h.2)
    have hb : b < j := by omega
    rw [mul_assoc, PadicBalance.grid_shift (hy a b) hb, mul_zero, smul_zero]
  refine ⟨Finsupp.liftAddHom g, ?_, (injective_iff_map_eq_zero _).mpr (fun u he =>
    by_contra fun hu => hi u hu 0 (he.trans (smul_zero m).symm)), hi⟩
  simp [eval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm]

end

end AllOrders
