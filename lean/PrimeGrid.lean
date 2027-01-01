module

public import PrimeChart

/-!
An integral grid with two independent jet depths. All auxiliary binomial factors
are chosen in the source. One map detects every weighted top corner.
-/

@[expose] public section

namespace PrimeGrid
open TensorProduct
variable {p e : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Kq" => ZMod (p ^ e)
local notation "Aq" => Series Kq
local notation "E2" => Chart (p := p) (e := e)
local notation "π2" => projectSeries (p := p) (e := e)
local notation "L2" => inclL (p := p) (e := e)
local notation "R2" => inclR (p := p) (e := e)
local notation "ordq" => (p ^ e : ℕ)
variable {S E : Type} [CommRing S] [Algebra (PadicInt p) S] [CommRing E]

theorem eval_jet_map {f : Dq → S} (hf : Powers f) {a : Dq} {u : S}
    {n : ℕ} {c : ℕ → Dq}
    (hd : f a - cutJet (f 1-1) (n+1) c = (f 1-1)^(n+1)*u)
    (ρ : S →+* Aq) (F : S ⊗[Dq] S →+* E2)
    (hL : F.comp (lf (p := p) S) = (L2).comp ρ) (hR : F.comp (rt (p := p) S) = (R2).comp ρ)
    {v : Bool} (h : ρ (f 1) = 1 + vr v) :
    L2 (vr v)*(L2 (vr v)^n * F (bar f a u)) = dip L2 R2 (fun w => ρ (f w)) a := by
  have h₁ : ∀ s, F (lf (p := p) S s) = L2 (ρ s) := DFunLike.congr_fun hL
  have h₂ : ∀ s, F (rt (p := p) S s) = R2 (ρ s) := DFunLike.congr_fun hR
  have h₀ : F (lf (p := p) S (f 1)) = F (rt (p := p) S (f 1)) := by
    rw [h₁,h₂,h,map_add,map_add,map_one,map_one,agree]
  have he := eval_jet hf hd F h₀
  rw [hL,hR,h₁,map_sub,map_one,h,add_sub_cancel_left,pow_succ',mul_assoc] at he
  exact he

/-- Choose the remainder before taking any quotient. -/
noncomputable def tail (m : ℕ) (f : Dq → S) (a : Dq) : S ⊗[Dq] S :=
  Classical.choose (IntegralGrid.binomial_remainder m
    (dip (lf (p := p) S) (rt (p := p) S) f a))

theorem tail_identity (m : ℕ) {f : Dq → S} (hf : Powers f) (a : Dq)
    (F : S ⊗[Dq] S →+* E) :
    let L := F.comp (lf (p := p) S)
    let R := F.comp (rt (p := p) S)
    (m:E) * dip L R f a + dip L R f a ^ 2 * F (tail m f a) =
      dip L R f (a * (m:Dq)) := by
  intro L R
  have h := congrArg F (Classical.choose_spec (IntegralGrid.binomial_remainder m
    (dip (lf (p := p) S) (rt (p := p) S) f a)))
  have h' : F (dip (lf (p := p) S) (rt (p := p) S) f a) = dip L R f a := by
    rw [dip,map_sub,map_mul,map_one]
    rfl
  simp only [map_sub,map_pow,map_add,map_one,map_mul,map_natCast,h'] at h
  refine h.symm.trans ?_
  rw [dip,add_sub_cancel,dip]
  exact congrArg (fun x : E => x - 1) (power_mul (power_ratio L R hf) a m).symm

noncomputable def grid_term (m : ℕ) (f g : Dq → S) (a b c d : Dq) (i : ℕ) (u v w z : S) : S ⊗[Dq] S :=
  lf (p := p) S (f 1-1)^(i+1) * (bar f a u ^ 2 * bar g d z * tail m f a - bar f c w ^ 2 * bar g b v * tail m f c)

theorem grid_vanish (m : ℕ) (f g : Dq → S) (hf : Powers f) (hg : Powers g)
    (a b c d : Dq) (i j : ℕ) (u v w z : S) {k q r s : ℕ → Dq}
    (hu : f a-cutJet (f 1-1) (i+1) k = (f 1-1)^(i+1)*u)
    (hv : g b-cutJet (g 1-1) (j+1) q = (g 1-1)^(j+1)*v)
    (hw : f c-cutJet (f 1-1) (i+1) r = (f 1-1)^(i+1)*w)
    (hz : g d-cutJet (g 1-1) (j+1) s = (g 1-1)^(j+1)*z)
    (F : S ⊗[Dq] S →+* E)
    (hb : Binds m (F.comp (lf (p := p) S)) (F.comp (rt (p := p) S)) f g a b c d) :
    let t := F (grid_term m f g a b c d i u v w z)
    (m:E)*t = 0 ∧ F (lf (p := p) S (f 1-1))^(i+1)*t = 0 ∧ F (lf (p := p) S (g 1-1))^(j+1)*t = 0 := by
  obtain ⟨h₁,h₂,ha,hc,hab,hcd⟩ := hb
  have hsq (t : Dq) (ht : F.comp (lf (p := p) S) (f (t*(m:Dq))) =
        F.comp (rt (p := p) S) (f (t*(m:Dq)))) :
      dip (F.comp (lf (p := p) S)) (F.comp (rt (p := p) S)) f (t*(m:Dq)) = 0 := by
    rw [dip,ht,← map_mul,power_inv hf,map_one,sub_self]
  simp only [grid_term,map_mul F,map_sub F,map_pow F]
  rw [and_comm, and_assoc]
  refine IntegralGrid.annihilation _ (F (lf (p := p) S (g 1-1))^(j+1)) _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · apply sub_eq_zero.mp
    rw [eval_jet hf hu F h₁,eval_jet hg hv F h₂,dip_mixed _ _ hf hg,hab,sub_self,zero_mul]
  · apply sub_eq_zero.mp
    rw [eval_jet hf hw F h₁,eval_jet hg hz F h₂,dip_mixed _ _ hf hg,hcd,sub_self,zero_mul]
  · rw [eval_jet hf hu F h₁,tail_identity m hf a F,hsq _ ha]
  · rw [eval_jet hf hw F h₁,tail_identity m hf c F,hsq _ hc]

theorem grid_factor (x y B C D F u v : E) (i j : ℕ) :
    x^i*y^j * (x^(i+1) * (B^2*F*u-D^2*C*v)) =
    x * ((x^i*B)^2 * (y^j*F)*u-(x^i*D)^2 * (y^j*C)*v) := by ring

theorem grid_survives {f g : Dq → S} (hf : IntegralAxis f) (hg : IntegralAxis g)
    (jf : JetAxis f) (jg : JetAxis g) (ρ : S →+* Aq)
    (he : ρ (f 1) = 1 + vr false) (hk : ρ (g 1) = 1 + vr true)
    {a b c d : Dq} (hgood : Good (fun i => ρ (f i)) (fun i => ρ (g i)) a b c d) :
    ∃ (I : Ideal E2) (P : S ⊗[Dq] S →+* (E2 ⧸ I)),
      Binds ordq (P.comp (lf (p := p) S)) (P.comp (rt (p := p) S)) f g a b c d ∧
      ∀ i j : ℕ, ∃ z : S ⊗[Dq] S,
        (∀ t : ℕ, 0 < t → t < ordq → (t : E2 ⧸ I) * (P (lf (p := p) S (f 1-1))^i * P (lf (p := p) S (g 1-1))^j * P z) ≠ 0) ∧
        (∀ (U : Type) [CommRing U] (F : S ⊗[Dq] S →+* U),
          Binds ordq (F.comp (lf (p := p) S)) (F.comp (rt (p := p) S)) f g a b c d →
          (ordq:U)*F z = 0 ∧ F (lf (p := p) S (f 1-1))^(i+1)*F z = 0 ∧
            F (lf (p := p) S (g 1-1))^(j+1)*F z = 0) := by
  have hf' := reduce_axis hf ρ he
  have hg' := reduce_axis hg ρ hk
  have hn := detect hf' hg' hgood
  obtain ⟨P,hL,hR⟩ := tensor_map_exists ((L2).comp ρ) ((R2).comp ρ)
    (agree_base _ _ (char_m L2))
  let I : Ideal E2 := core (p := p) (e := e) (dip L2 R2 (fun i => ρ (f i))) (dip L2 R2 (fun i => ρ (g i))) a b c d
  let Q := Ideal.Quotient.mk I
  refine ⟨I,Q.comp P,?_,?_⟩
  · rw [RingHom.comp_assoc,RingHom.comp_assoc,hL,hR]
    have h := core_binds hf' hg' a b c d
    simp only [Binds,RingHom.comp_apply,map_mul] at h ⊢
    exact h
  intro i j
  obtain ⟨k,u,hu⟩ := jf a (i+1)
  obtain ⟨q,v,hv⟩ := jg b (j+1)
  obtain ⟨r,w,hw⟩ := jf c (i+1)
  obtain ⟨s,z,hz⟩ := jg d (j+1)
  refine ⟨grid_term ordq f g a b c d i u v w z,?_,?_⟩
  · intro t ht hlt
    simp only [RingHom.comp_apply,← map_natCast Q,← map_pow Q,← map_mul Q]
    apply mt Ideal.Quotient.eq_zero_iff_mem.mp
    have ex : P (lf (p := p) S (f 1-1)) = L2 (vr false) := by
      change P.comp (lf (p := p) S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,he,add_sub_cancel_left]
    have ey : P (lf (p := p) S (g 1-1)) = L2 (vr true) := by
      change P.comp (lf (p := p) S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,hk,add_sub_cancel_left]
    simp only [grid_term,map_mul P,map_sub P,map_pow P,ex,ey]
    have ht' (w' : Dq) :
        dip L2 R2 (fun i => ρ (f i)) w' ^ 2 * P (tail ordq f w') =
          dip L2 R2 (fun i => ρ (f i)) (w'*(ordq:Dq)) := by
      have h := tail_identity ordq hf.law w' P
      simp only [char_m L2,zero_mul,zero_add,hL,hR] at h
      exact h
    rw [grid_factor,← mul_assoc]
    exact hn t ht hlt _ _ (ht' a) (ht' c) _ _ _ _ (eval_jet_map hf.law hu ρ P hL hR he)
      (eval_jet_map hg.law hv ρ P hL hR hk) (eval_jet_map hf.law hw ρ P hL hR he)
      (eval_jet_map hg.law hz ρ P hL hR hk)
  · intro U _ F h
    exact grid_vanish ordq f g hf.law hg.law a b c d i j u v w z hu hv hw hz F h

end PrimeGrid
