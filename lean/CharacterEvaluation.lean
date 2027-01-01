module

public import PadicPlane

/-!
# Power-series evaluation modulo every power of p
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct
noncomputable section
open OMA.S_mo_300445 Topology Filter
open scoped Padic TensorProduct
variable (p e : ℕ) [hp : Fact p.Prime]

abbrev Coeff (p e : ℕ) := ZMod (p^e)

abbrev Series (p e : ℕ) := PS (Coeff p e)

noncomputable def baseIdeal : Ideal (Series p e) := Ideal.span (Set.range (vr (Coeff p e)))
abbrev Tr (n : ℕ) := (Series p e) ⧸ ((baseIdeal p e) ^ n)
noncomputable def pr (n : ℕ) : Series p e →+* Tr p e n := Ideal.Quotient.mk _
noncomputable def xt (n : ℕ) (b : Bool) : Tr p e n := pr p e n (1 + vr (Coeff p e) b)

omit hp in
theorem series_char : (p : Series p e)^e = 0 :=
  (Nat.cast_pow p e).symm.trans
    ((map_natCast (algebraMap (Coeff p e) (Series p e)) (p^e)).symm.trans
      (congrArg (algebraMap (Coeff p e) (Series p e)) (CharP.cast_eq_zero (Coeff p e) (p^e))
        |>.trans (map_zero _)))

omit hp in
theorem xt_period (n : ℕ) (b : Bool) : xt p e n b ^ (p^(e*n)) = 1 := by
  have hv : vr (Coeff p e) b ∈ baseIdeal p e := Ideal.subset_span (Set.mem_range_self b)
  rw [xt, ← map_pow, ← map_one (pr p e n), pow_mul, pr, Ideal.Quotient.eq]
  exact ((baseIdeal p e)^n).mem_of_dvd
    ((pow_dvd_pow _ (Nat.le_succ n)).trans
      (power_rise ((Nat.cast_pow p e).trans (series_char p e)) (by simp) n))
    (Ideal.pow_mem_pow hv n)

noncomputable def px (n : ℕ) (b : Bool) (a : ℤ_[p]) := xt p e n b ^ a.appr (e*n)

theorem px_eval (n : ℕ) (b : Bool) (x : ℤ_[p]) (a : ℕ) (ha : x-↑a ∈ vecIdeal (e*n)) :
    px p e n b x = xt p e n b ^ a := pow_eq_pow_of_modEq (appr_mod (e*n) x a ha) (xt_period p e n b)

theorem px_trivial {n : ℕ} (b : Bool) {x : ℤ_[p]} (hx : x ∈ vecIdeal (e*n)) :
    px p e n b x = 1 := by
  rw [px_eval p e n b x 0 (by simpa using hx),pow_zero]

theorem px_law (n : ℕ) (b : Bool) : Powers (px p e n b) := by
  refine ⟨px_trivial p e b (Ideal.zero_mem _),fun a c => ?_⟩
  change px p e n b (a+c) = xt p e n b ^ a.appr (e*n) * xt p e n b ^ c.appr (e*n)
  rw [← pow_add]
  apply px_eval
  rw [Nat.cast_add,add_sub_add_comm]
  exact (vecIdeal (e*n)).add_mem (appr_mem (e*n) a) (appr_mem (e*n) c)

noncomputable def pairPower (n : ℕ) : (Plane p) →* Tr p e n where
  toFun := fun g => px p e n false g.toAdd.1 * px p e n true g.toAdd.2
  map_one' := by
    change px p e n false 0 * px p e n true 0 = 1
    rw [(px_law p e n false).zero,(px_law p e n true).zero,mul_one]
  map_mul' g h := by
    change px p e n false (g.toAdd.1+h.toAdd.1) * px p e n true (g.toAdd.2+h.toAdd.2) = _
    rw [(px_law p e n false).add,(px_law p e n true).add]
    ring

theorem grid_le_ker (n : ℕ) : (grid (e*n)).toSubgroup ≤ (pairPower p e n).ker := by
  intro g hg
  change px p e n false g.toAdd.1 * px p e n true g.toAdd.2 = 1
  rw [px_trivial p e _ hg.1,px_trivial p e _ hg.2,mul_one]

noncomputable def finitePower (n : ℕ) : ((Plane p) ⧸ (grid (e*n)).toSubgroup) →* Tr p e n :=
  QuotientGroup.lift _ (pairPower p e n) (grid_le_ker p e n)

theorem px_step {m n : ℕ} (h : m ≤ n) (b : Bool) (a : ℤ_[p]) :
    Ideal.Quotient.factorPow (baseIdeal p e) h (px p e n b a) = px p e m b a := by
  rw [px, map_pow, px_eval p e m b a (a.appr (e*n)) (vec_mono (Nat.mul_le_mul_left e h) (appr_mem (e*n) a))]
  rfl

theorem pair_step {m n : ℕ} (h : m ≤ n) (g : (Plane p)) :
    Ideal.Quotient.factorPow (baseIdeal p e) h (pairPower p e n g) = pairPower p e m g := by
  change Ideal.Quotient.factorPow (baseIdeal p e) h (px p e n false g.toAdd.1 * px p e n true g.toAdd.2) =
    px p e m false g.toAdd.1 * px p e m true g.toAdd.2
  rw [map_mul,px_step,px_step]

theorem pair_hor (n : ℕ) : pairPower p e n (hor 1) = xt p e n false := by
  change px p e n false 1 * px p e n true 0 = _
  rw [(px_law p e n true).zero,mul_one,px_eval p e n false 1 1 (by simp),pow_one]

theorem pair_ver (n : ℕ) : pairPower p e n (ver 1) = xt p e n true := by
  change px p e n false 0 * px p e n true 1 = _
  rw [(px_law p e n false).zero,one_mul,px_eval p e n true 1 1 (by simp),pow_one]

noncomputable def digit (n : ℕ) : ℤ_[p] →+* Tr p e n :=
  (pr p e n).comp ((algebraMap (Coeff p e) (Series p e)).comp (PadicInt.toZModPow e))

noncomputable def evaluateStage (n : ℕ) : Stage ℤ_[p] (grid (p := p) (e*n)) →+* Tr p e n :=
  letI := (digit p e n).toAlgebra
  (MonoidAlgebra.lift ℤ_[p] (Tr p e n) _ (finitePower p e n)).toRingHom

theorem evScalar (n : ℕ) (a : ℤ_[p]) :
    evaluateStage p e n (algebraMap ℤ_[p] (Stage ℤ_[p] (grid (p := p) (e*n))) a) = digit p e n a := by
  let := (digit p e n).toAlgebra
  exact (MonoidAlgebra.lift ℤ_[p] (Tr p e n) _ (finitePower p e n)).commutes a

theorem evGroup (n : ℕ) (x : (Plane p)) :
    evaluateStage p e n ((ge x).val (grid (p := p) (e*n))) = pairPower p e n x := by
  let := (digit p e n).toAlgebra
  exact MonoidAlgebra.lift_of (finitePower p e n) (QuotientGroup.mk' (grid (p := p) (e*n)).toSubgroup x)

theorem evStep {m n : ℕ} (h : m ≤ n) (x : Stage ℤ_[p] (grid (p := p) (e*n))) :
    (Ideal.Quotient.factorPow (baseIdeal p e) h) (evaluateStage p e n x) =
    evaluateStage p e m (transition ℤ_[p] (grid_mono (p := p) (Nat.mul_le_mul_left e h)) x) := by
  induction x using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change (Ideal.Quotient.factorPow (baseIdeal p e) h) (evaluateStage p e n ((ge g).val (grid (p := p) (e*n)))) =
      evaluateStage p e m (transition ℤ_[p] (grid_mono (p := p) (Nat.mul_le_mul_left e h)) ((ge g).val (grid (p := p) (e*n))))
    rw [(ge g).property _ _ (grid_mono (p := p) (Nat.mul_le_mul_left e h)),evGroup,evGroup,pair_step]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha =>
    rw [Algebra.smul_def,map_mul,map_mul,map_mul,map_mul,
      AlgHom.commutes,evScalar,evScalar,ha]
    rfl

noncomputable def stageAt (U : (OpenNormal p)) : (Complete p) →+* Stage ℤ_[p] U where
  toFun s := s.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def finiteEv (n : ℕ) : (Complete p) →+* Tr p e n :=
  (evaluateStage p e n).comp (stageAt p (grid (p := p) (e*n)))

theorem ev_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (baseIdeal p e) h).comp (finiteEv p e n) = finiteEv p e m := by
  apply RingHom.ext
  intro z
  change (Ideal.Quotient.factorPow (baseIdeal p e) h) (evaluateStage p e n (z.val (grid (p := p) (e*n)))) =
    evaluateStage p e m (z.val (grid (p := p) (e*m)))
  rw [evStep,z.property]

omit hp in
theorem baseComplete : IsAdicComplete (baseIdeal p e) (Series p e) := by
  unfold baseIdeal vr
  infer_instance

noncomputable def rho : (Complete p) →+* (Series p e) :=
  letI := baseComplete p e
  IsAdicComplete.liftRingHom (baseIdeal p e) (finiteEv p e) (ev_compat p e)

theorem rho_eval (x : (Plane p)) (s : (Series p e))
    (h : ∀ n, pairPower p e n x = pr p e n s) : rho p e (ge x) = s := by
  have := baseComplete p e
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := (baseIdeal p e))
  intro n
  rw [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
  rw [rho, IsAdicComplete.mk_liftRingHom]
  exact (evGroup p e n x).trans (h n)

theorem rho_hor : rho p e (ge (hor 1)) = 1 + vr (Coeff p e) false :=
  rho_eval p e _ _ (pair_hor p e)

theorem rho_ver : rho p e (ge (ver 1)) = 1 + vr (Coeff p e) true :=
  rho_eval p e _ _ (pair_ver p e)

abbrev charX (a : ℤ_[p]) := rho p e (ge (hor a))
abbrev charY (a : ℤ_[p]) := rho p e (ge (ver a))

theorem reduce_axis {S : Type} [CommRing S] {f : ℤ_[p] → S} (hf : IntegralAxis f) (ρ : S →+* Series p e)
    {v : Bool} (he : ρ (f 1) = 1 + vr (Coeff p e) v) : Axis v (fun a => ρ (f a)) := by
  refine ⟨⟨e, series_char p e⟩, power_comap hf.law ρ,he,fun a => ?_⟩
  have h := map_dvd ρ (hf.divides a)
  rw [map_sub,map_sub,map_one,he,add_sub_cancel_left] at h
  exact h

theorem axisX : Axis false (charX p e) := reduce_axis p e int_hor (rho p e) (rho_hor p e)
theorem axisY : Axis true (charY p e) := reduce_axis p e int_ver (rho p e) (rho_ver p e)

def Chosen (a b c d : ℤ_[p]) : Prop :=
  ∀ r, Good (p^r) (charX p r) (charY p r) a b c d

/-- The same parameters work at every precision. -/
theorem choose_all : ∃ a b c d, Chosen p a b c d :=
  letI : Uncountable ℤ_[p] := many_pads
  simultaneous (fun r => Good (p^r) (charX p r) (charY p r))
    (fun r => exists_parameters (axisX p r) (axisY p r) _ (pow_pos hp.out.pos _))

end

end AllOrders
