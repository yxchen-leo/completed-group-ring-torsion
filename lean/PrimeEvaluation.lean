module

public import PrimeSeparation

/-!
# Finite quotient maps at precision p^e

Truncation at order n uses the subgroup p^(e*n) rather than p^n.
The elementary congruence raise_dvd supplies the required period.
-/

@[expose] public section

namespace PrimeGrid
open OMA.S_mo_300445
variable (p e : ℕ) [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Kq" => ZMod (p ^ e)
local notation "Aq" => Series Kq
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
local notation "ONq" => OpenNormalSubgroup Gq

noncomputable def vecIdeal (n : ℕ) : Ideal Dq := Ideal.span {(p:Dq)^(e*n)}
theorem open_vec (n : ℕ) : IsOpen (vecIdeal p e n : Set Dq) := by
  have he : (vecIdeal p e n : Set Dq) = Metric.closedBall (0 : Dq) ((p:ℝ)^(-((e*n : ℕ):ℤ))) := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa [vecIdeal] using (PadicInt.norm_le_pow_iff_mem_span_pow x (e*n)).symm
  rw [he]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (show 0 < (p : ℝ) by exact_mod_cast hp.out.pos) _).ne'

noncomputable def grid (n : ℕ) : ONq where
  carrier := {g | g.toAdd.1 ∈ vecIdeal p e n ∧ g.toAdd.2 ∈ vecIdeal p e n}
  one_mem' := ⟨Ideal.zero_mem _,Ideal.zero_mem _⟩
  mul_mem' := fun ha hb =>
    ⟨(vecIdeal p e n).add_mem ha.1 hb.1,(vecIdeal p e n).add_mem ha.2 hb.2⟩
  inv_mem' := fun ha => ⟨(vecIdeal p e n).neg_mem ha.1,(vecIdeal p e n).neg_mem ha.2⟩
  isOpen' := (open_vec p e n).prod (open_vec p e n)

theorem vec_mono {n m : ℕ} (h : m ≤ n) : vecIdeal p e n ≤ vecIdeal p e m :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (pow_dvd_pow _ (Nat.mul_le_mul_left e h)))

theorem grid_mono {n m : ℕ} (h : m ≤ n) : grid p e n ≤ grid p e m :=
  fun _ hg => ⟨(vec_mono p e) h hg.1,(vec_mono p e) h hg.2⟩

noncomputable def baseIdeal : Ideal Aq := Ideal.span (Set.range vr)
abbrev Tr (n : ℕ) := Aq ⧸ ((baseIdeal p e) ^ n)
noncomputable def pr (n : ℕ) : Aq →+* Tr p e n := Ideal.Quotient.mk _
noncomputable def xt (n : ℕ) (b : Bool) : Tr p e n := pr p e n (1+vr b)

omit hp in
theorem xt_period (n : ℕ) (b : Bool) : xt p e n b ^ (p^(e*n)) = 1 := by
  have hv : vr (K := Kq) b ∈ (baseIdeal p e) := Ideal.subset_span (Set.mem_range_self b)
  have hd := raise_dvd (char_m (p := p) (e := e) (RingHom.id Aq))
    (a := 1 + vr b) (show vr b ∣ (1 : Aq) + vr b - 1 by rw [add_sub_cancel_left]) n
  rw [← pow_mul] at hd
  have hm := ((baseIdeal p e)^n).mem_of_dvd
    ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) (Ideal.pow_mem_pow hv n)
  unfold xt
  rw [← map_pow]
  apply sub_eq_zero.mp
  rw [← map_one (pr p e n),← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hm

noncomputable def px (n : ℕ) (b : Bool) (a : Dq) := xt p e n b ^ a.appr (e*n)

theorem appr_mod (n : ℕ) (x : Dq) (a : ℕ) (ha : x-↑a ∈ vecIdeal p e n) :
    x.appr (e*n) ≡ a [MOD p^(e*n)] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact PadicInt.zmod_congr_of_sub_mem_span (e*n) x _ _ (PadicInt.appr_spec (e*n) x) ha

theorem appr_mem (n : ℕ) (x : Dq) : x - ↑(x.appr (e*n)) ∈ vecIdeal p e n :=
  PadicInt.appr_spec (e*n) x

theorem px_eval (n : ℕ) (b : Bool) (x : Dq) (a : ℕ) (ha : x-↑a ∈ vecIdeal p e n) :
    px p e n b x = xt p e n b ^ a := pow_eq_pow_of_modEq (appr_mod p e n x a ha) (xt_period p e n b)

theorem px_trivial {n : ℕ} (b : Bool) {x : Dq} (hx : x ∈ vecIdeal p e n) :
    px p e n b x = 1 := by
  rw [px_eval p e n b x 0 (by simpa using hx),pow_zero]

theorem px_law (n : ℕ) (b : Bool) : Powers (px p e n b) := by
  refine ⟨(px_trivial p e) b (Ideal.zero_mem _),fun a c => ?_⟩
  change px p e n b (a+c) = xt p e n b ^ a.appr (e*n) * xt p e n b ^ c.appr (e*n)
  rw [← pow_add]
  apply (px_eval p e)
  rw [Nat.cast_add,add_sub_add_comm]
  exact (vecIdeal p e n).add_mem (appr_mem p e n a) (appr_mem p e n c)

noncomputable def pairPower (n : ℕ) : Gq →* Tr p e n where
  toFun := fun g => px p e n false g.toAdd.1 * px p e n true g.toAdd.2
  map_one' := by
    change px p e n false 0 * px p e n true 0 = 1
    rw [(px_law p e n false).zero,(px_law p e n true).zero,mul_one]
  map_mul' g h := by
    change px p e n false (g.toAdd.1+h.toAdd.1) * px p e n true (g.toAdd.2+h.toAdd.2) = _
    rw [(px_law p e n false).add,(px_law p e n true).add]
    ring

theorem grid_le_ker (n : ℕ) : (grid p e n).toSubgroup ≤ (pairPower p e n).ker := by
  intro g hg
  change px p e n false g.toAdd.1 * px p e n true g.toAdd.2 = 1
  rw [(px_trivial p e) _ hg.1,(px_trivial p e) _ hg.2,mul_one]

noncomputable def finitePower (n : ℕ) : (Gq ⧸ (grid p e n).toSubgroup) →* Tr p e n :=
  QuotientGroup.lift _ (pairPower p e n) (grid_le_ker p e n)

theorem px_step {m n : ℕ} (h : m ≤ n) (b : Bool) (a : Dq) :
    Ideal.Quotient.factorPow (baseIdeal p e) h (px p e n b a) = px p e m b a := by
  rw [px, map_pow, px_eval p e m b a (a.appr (e*n)) ((vec_mono p e) h (appr_mem p e n a))]
  rfl

theorem pair_step {m n : ℕ} (h : m ≤ n) (g : Gq) :
    Ideal.Quotient.factorPow (baseIdeal p e) h (pairPower p e n g) = pairPower p e m g := by
  change Ideal.Quotient.factorPow (baseIdeal p e) h (px p e n false g.toAdd.1 * px p e n true g.toAdd.2) =
    px p e m false g.toAdd.1 * px p e m true g.toAdd.2
  rw [map_mul,(px_step p e),(px_step p e)]

theorem pair_hor (n : ℕ) : pairPower p e n (hor 1) = xt p e n false := by
  change px p e n false 1 * px p e n true 0 = _
  rw [(px_law p e n true).zero,mul_one,px_eval p e n false 1 1 (by simp),pow_one]

theorem pair_ver (n : ℕ) : pairPower p e n (ver 1) = xt p e n true := by
  change px p e n false 0 * px p e n true 1 = _
  rw [(px_law p e n false).zero,one_mul,px_eval p e n true 1 1 (by simp),pow_one]



noncomputable def digit (n : ℕ) : Dq →+* Tr p e n :=
  (pr p e n).comp ((algebraMap Kq Aq).comp (PadicInt.toZModPow e))

noncomputable def evaluateStage (n : ℕ) : Stage Dq (grid p e n) →+* Tr p e n :=
  letI := (digit p e n).toAlgebra
  (MonoidAlgebra.lift Dq (Tr p e n) _ (finitePower p e n)).toRingHom

theorem evScalar (n : ℕ) (a : Dq) :
    evaluateStage p e n (algebraMap Dq (Stage Dq (grid p e n)) a) = digit p e n a := by
  let := (digit p e n).toAlgebra
  exact (MonoidAlgebra.lift Dq (Tr p e n) _ (finitePower p e n)).commutes a

theorem evGroup (n : ℕ) (x : Gq) :
    evaluateStage p e n ((ge x).val (grid p e n)) = pairPower p e n x := by
  let := (digit p e n).toAlgebra
  exact MonoidAlgebra.lift_of (finitePower p e n) (QuotientGroup.mk' (grid p e n).toSubgroup x)

theorem evStep {m n : ℕ} (h : m ≤ n) (x : Stage Dq (grid p e n)) :
    (Ideal.Quotient.factorPow (baseIdeal p e) h) (evaluateStage p e n x) =
    evaluateStage p e m (transition Dq ((grid_mono p e) h) x) := by
  induction x using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change (Ideal.Quotient.factorPow (baseIdeal p e) h) (evaluateStage p e n ((ge g).val (grid p e n))) =
      evaluateStage p e m (transition Dq ((grid_mono p e) h) ((ge g).val (grid p e n)))
    rw [(ge g).property _ _ ((grid_mono p e) h),(evGroup p e),(evGroup p e),(pair_step p e)]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha =>
    rw [Algebra.smul_def,map_mul,map_mul,map_mul,map_mul,
      AlgHom.commutes,(evScalar p e),(evScalar p e),ha]
    rfl

noncomputable def stageAt (U : ONq) : Sq →+* Stage Dq U where
  toFun s := s.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def finiteEv (n : ℕ) : Sq →+* Tr p e n :=
  (evaluateStage p e n).comp (stageAt p (grid p e n))

theorem ev_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (baseIdeal p e) h).comp (finiteEv p e n) = finiteEv p e m := by
  apply RingHom.ext
  intro z
  change (Ideal.Quotient.factorPow (baseIdeal p e) h) (evaluateStage p e n (z.val (grid p e n))) =
    evaluateStage p e m (z.val (grid p e m))
  rw [(evStep p e),z.property]

omit hp in
theorem baseComplete : IsAdicComplete (baseIdeal p e) Aq := by
  unfold baseIdeal vr
  infer_instance

noncomputable def rho : Sq →+* Aq :=
  letI := (baseComplete p e)
  IsAdicComplete.liftRingHom (baseIdeal p e) (finiteEv p e) (ev_compat p e)

theorem rho_eval (x : Gq) (s : Aq)
    (h : ∀ n, pairPower p e n x = pr p e n s) : (rho p e) (ge x) = s := by
  have := (baseComplete p e)
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := (baseIdeal p e))
  intro n
  rw [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
  rw [rho, IsAdicComplete.mk_liftRingHom]
  exact (evGroup p e n x).trans (h n)

theorem rho_hor : (rho p e) (ge (hor 1)) = 1 + vr false :=
  (rho_eval p e) _ _ (pair_hor p e)

theorem rho_ver : (rho p e) (ge (ver 1)) = 1 + vr true :=
  (rho_eval p e) _ _ (pair_ver p e)

end PrimeGrid
