module

public import CharacterEvaluation
public import CompletedMaps
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
# Finite polynomial approximations to the completed algebra
-/

@[expose] public section

namespace PlaneAlgebra
noncomputable section
open scoped TensorProduct
open AllOrders OMA.S_mo_300445
open scoped MvPowerSeries.WithPiTopology
open MvPowerSeries
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Poly (p : ℕ) [Fact p.Prime] := MvPolynomial Bool ℤ_[p]
abbrev Integral (p : ℕ) [Fact p.Prime] := MvPowerSeries Bool ℤ_[p]
abbrev Index := Bool →₀ ℕ

theorem vars_image (B : Type) [CommRing B] (n : ℕ) :
    Ideal.map (truncTotalAlgHom Bool B n) (Ideal.span (Set.range (vr B))) ≤
    Ideal.map (Ideal.Quotient.mk (MvPolynomial.idealOfVars Bool B ^ n))
      (MvPolynomial.idealOfVars Bool B) :=
  Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr fun _ ⟨s,hs⟩ =>
    let h : MvPolynomial.X s ∈ MvPolynomial.idealOfVars Bool B :=
      Ideal.subset_span (Set.mem_range_self _)
    let eq : truncTotalAlgHom Bool B n (vr B s) =
        Ideal.Quotient.mk (MvPolynomial.idealOfVars Bool B ^ n) (MvPolynomial.X s) :=
      (congrArg (truncTotalAlgHom Bool B n) (MvPolynomial.coe_X (R := B) s).symm).trans
        ((truncTotalAlgHom Bool B n).commutes (MvPolynomial.X s))
    hs ▸ (Ideal.mem_comap.mpr
      (eq.symm ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk (MvPolynomial.idealOfVars Bool B ^ n)) h)))

theorem low_zero {B : Type} [CommRing B] (f : PS B) {n : ℕ}
    (h : f ∈ (Ideal.span (Set.range (vr B)))^n) (i : Index) (hi : i.degree < n) :
    coeff i f = 0 :=
  let I := MvPolynomial.idealOfVars Bool B
  let hq := Ideal.map_pow (Ideal.Quotient.mk (I ^ n)) I n
  let hs := Ideal.mem_map_of_mem (truncTotalAlgHom Bool B n) h
  let e : truncTotalAlgHom Bool B n f = 0 :=
    (Ideal.mem_bot.mp (((Ideal.map_pow _ _ _).le.trans
      ((pow_le_pow_left' (vars_image B n) n).trans
        (hq.symm.le.trans (Ideal.map_quotient_self _).le))) hs))
  (coeff_truncTotal f hi).symm.trans
    ((MvPolynomial.mem_pow_idealOfVars_iff' n (truncTotal n f)).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp e) i hi)

theorem finite_rho (e n : ℕ) (c : Complete p) :
    pr p e n (rho p e c) = finiteEv p e n c :=
  letI := baseComplete p e
  IsAdicComplete.mk_liftRingHom _ _ (ev_compat p e) n c

theorem low_rho (e n : ℕ) {a b : Complete p} (h : finiteEv p e n a = finiteEv p e n b)
    (i : Index) (hi : i.degree < n) :
    coeff i (rho p e a) = coeff i (rho p e b) :=
  sub_eq_zero.mp ((map_sub (coeff i) _ _).symm.trans
    (low_zero _ (n := n) (Ideal.Quotient.eq.mp ((finite_rho e n a).trans
      (h.trans (finite_rho e n b).symm))) i hi))

theorem rho_scalar (e : ℕ) (b : ℤ_[p]) :
    rho p e (algebraMap ℤ_[p] (Complete p) b) = C (PadicInt.toZModPow e b) :=
  MvPowerSeries.ext fun i =>
    let n := i.degree + 1
    let h : pr p e n (rho p e (algebraMap ℤ_[p] (Complete p) b)) =
        pr p e n (C (PadicInt.toZModPow e b)) :=
      (finite_rho e n _).trans (evScalar p e n b)
    sub_eq_zero.mp ((map_sub (coeff i) _ _).symm.trans
      (low_zero _ (n := n) (Ideal.Quotient.eq.mp h) i (Nat.lt_succ_self _)))

def axis (p : ℕ) [Fact p.Prime] (s : Bool) : Plane p :=
  if s then ver 1 else hor 1

def realize (p : ℕ) [Fact p.Prime] : Poly p →ₐ[ℤ_[p]] Complete p :=
  MvPolynomial.aeval fun s => ge (axis p s) - 1

def red (p : ℕ) [Fact p.Prime] (e : ℕ) : Integral p →+* Series p e :=
  MvPowerSeries.map (PadicInt.toZModPow e)

theorem realize_X (s : Bool) : realize p (MvPolynomial.X s) = ge (axis p s) - 1 :=
  MvPolynomial.aeval_X _ _

theorem rho_axis (e : ℕ) (s : Bool) : rho p e (ge (axis p s)) = 1 + X s :=
  Bool.rec (rho_hor p e) (rho_ver p e) s

theorem rho_realize (e : ℕ) (P : Poly p) :
    rho p e (realize p P) = red p e (P : Integral p) :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (rho p e).comp (realize p).toRingHom)
    (g := (red p e).comp (algebraMap (Poly p) (Integral p)))
    (fun b => (congrArg (rho p e) ((realize p).commutes b)).trans
      ((rho_scalar e b).trans
        ((MvPowerSeries.map_C _ _).symm.trans
          (congrArg (red p e) (MvPolynomial.coe_C b).symm))))
    (fun s => (congrArg (rho p e) (realize_X s)).trans
      ((map_sub _ _ _).trans ((congrArg₂ (· - ·) (rho_axis e s) (map_one _)).trans
        ((add_sub_cancel_left _ _).trans
          ((MvPowerSeries.map_X _ _).symm.trans
            (congrArg (red p e) (MvPolynomial.coe_X s).symm))))))) P

theorem low_realize (e n : ℕ) {z : Complete p} (P : Poly p)
    (h : z.val (grid (e*n)) = (realize p P).val (grid (e*n))) (i : Index) (hi : i.degree < n) :
    coeff i (rho p e z) = PadicInt.toZModPow e (P.coeff i) :=
  (low_rho e n (congrArg (evaluateStage p e n) h) i hi).trans
    ((congrArg (coeff i) (rho_realize e P)).trans
      ((MvPowerSeries.coeff_map _ _ _).trans
        (congrArg (PadicInt.toZModPow e) (MvPolynomial.coeff_coe _ _))))

def sample (p : ℕ) [Fact p.Prime] (i j : ℕ) : Poly p :=
  (1 + MvPolynomial.X false)^i * (1 + MvPolynomial.X true)^j

theorem sample_value (i j : ℕ) :
    realize p (sample p i j) = ge (hor i * ver j) := by
  simp only [sample,map_mul,map_pow,map_add,map_one,realize_X,add_sub_cancel,
    hor_nat,ver_nat,axis,Bool.false_eq_true,ite_false,ite_true]

theorem representative (U : OpenNormal p) (g : Plane p) :
    ∃ i j : ℕ, (↑(hor (p := p) i * ver (p := p) j) : Plane p ⧸ U.toSubgroup) = ↑g :=
  (grid_cofinal U).elim fun n h =>
    ⟨g.toAdd.1.appr n,g.toAdd.2.appr n,QuotientGroup.eq.mpr (h
      (show (hor (p := p) (g.toAdd.1.appr n) * ver (p := p) (g.toAdd.2.appr n))⁻¹ * g ∈ grid n from
        (show -((↑(g.toAdd.1.appr n) : ℤ_[p]) + 0) + g.toAdd.1 ∈ vecIdeal n ∧
            -(0 + (↑(g.toAdd.2.appr n) : ℤ_[p])) + g.toAdd.2 ∈ vecIdeal n from by
          simpa only [zero_add,add_zero,sub_eq_neg_add] using
            And.intro (appr_mem n g.toAdd.1) (appr_mem n g.toAdd.2))))⟩

theorem poly_onto (U : OpenNormal p) :
    Function.Surjective ((atStage U).comp (realize p)) :=
  let F := (atStage U).comp (realize p)
  fun z => MonoidAlgebra.induction_on
    (motive := fun x => ∃ P : Poly p, F P = x) z
    (fun t => (QuotientGroup.mk_surjective t).elim fun g hg =>
      (representative U g).elim fun i hi => hi.elim fun j hj =>
        ⟨sample p i j,(congrArg (atStage U) (sample_value i j)).trans
          (congrArg (MonoidAlgebra.of ℤ_[p] _) (hj.trans hg))⟩)
    (fun _ _ hx hy => hx.elim fun P hP => hy.elim fun Q hQ =>
      ⟨P+Q,(map_add F _ _).trans (congrArg₂ (· + ·) hP hQ)⟩)
    (fun r _ hx => hx.elim fun P hP => ⟨r • P,(map_smul F _ _).trans (congrArg (r • ·) hP)⟩)

theorem poly_mod (U : OpenNormal p) (z : Complete p) :
    ∃ P, z.val U = (realize p P).val U :=
  (poly_onto U (z.val U)).imp fun _ h => h.symm

theorem red_ext {f g : Integral p} (h : ∀ e, red p e f = red p e g) : f = g :=
  MvPowerSeries.ext fun i => PadicInt.ext_of_toZModPow.mp fun e =>
    (MvPowerSeries.coeff_map (PadicInt.toZModPow e) i f).symm.trans
      ((congrArg (coeff i) (h e)).trans (MvPowerSeries.coeff_map _ _ _))

variable (e : ℕ) (U : OpenNormal p)

def reduceStage : Complete p →+* Stage (Coeff p e) U :=
  (MonoidAlgebra.mapRingHom _ (PadicInt.toZModPow e)).comp (stageAt p U)

theorem stage_red_ext {x y : Complete p} (h : ∀ e, reduceStage e U x = reduceStage e U y) :
    x.val U = y.val U :=
  MonoidAlgebra.ext (Finsupp.ext fun i => PadicInt.ext_of_toZModPow.mp fun k =>
    (MonoidAlgebra.coeff_mapRingHom (PadicInt.toZModPow k) (x.val U) i).symm.trans
      ((congrArg (fun w : Stage (Coeff p k) U => w.coeff i) (h k)).trans
        (MonoidAlgebra.coeff_mapRingHom _ _ _)))

theorem stage_red_scalar (b : ℤ_[p]) :
    reduceStage e U (algebraMap ℤ_[p] (Complete p) b) =
      algebraMap (Coeff p e) (Stage (Coeff p e) U) (PadicInt.toZModPow e b) :=
  MonoidAlgebra.mapRingHom_single (PadicInt.toZModPow e) 1 b

theorem stage_red_ge (g : Plane p) :
    reduceStage e U (ge g) =
      MonoidAlgebra.of (Coeff p e) _ (QuotientGroup.mk' U.toSubgroup g) :=
  (MonoidAlgebra.mapRingHom_single (PadicInt.toZModPow e) _ 1).trans
    (congrArg (MonoidAlgebra.single _) (map_one _))

def redEval : MvPolynomial Bool (Coeff p e) →+* Stage (Coeff p e) U :=
  MvPolynomial.eval₂Hom (algebraMap _ _) (fun s => reduceStage e U (ge (axis p s)) - 1)

theorem redEval_X (s : Bool) :
    redEval e U (MvPolynomial.X s) = reduceStage e U (ge (axis p s)) - 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem redEval_C (b : Coeff p e) :
    redEval e U (MvPolynomial.C b) = algebraMap (Coeff p e) (Stage (Coeff p e) U) b :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem red_on_poly (P : Poly p) :
    reduceStage e U (realize p P) = redEval e U (MvPolynomial.map (PadicInt.toZModPow e) P) :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (reduceStage e U).comp (realize p).toRingHom)
    (g := (redEval e U).comp (MvPolynomial.map (PadicInt.toZModPow e)))
    (fun b => (congrArg (reduceStage e U) ((realize p).commutes b)).trans
      ((stage_red_scalar e U b).trans
        ((redEval_C e U _).symm.trans
          (congrArg (redEval e U) (MvPolynomial.map_C (PadicInt.toZModPow e) b).symm))))
    (fun s => (congrArg (reduceStage e U) (realize_X s)).trans
      ((map_sub _ _ _).trans ((congrArg (reduceStage e U (ge (axis p s)) - ·) (map_one (reduceStage e U))).trans
        ((redEval_X e U s).symm.trans
          (congrArg (redEval e U) (MvPolynomial.map_X (PadicInt.toZModPow e) s).symm)))))) P

theorem stage_exponent : (p : Stage (Coeff p e) U)^e = 0 :=
  (map_natCast (algebraMap (Coeff p e) (Stage (Coeff p e) U)) p).symm ▸
    ((map_pow (algebraMap (Coeff p e) (Stage (Coeff p e) U)) (p : Coeff p e) e).symm.trans
      ((congrArg _ ((Nat.cast_pow p e).symm.trans (ZMod.natCast_self _))).trans (map_zero _)))

theorem stage_power (g : Plane p) :
    ∃ k, (reduceStage e U (ge g))^(p^k) = 1 :=
  (pro_p U (QuotientGroup.mk' U.toSubgroup g)).imp fun k hk =>
    let ι := MonoidAlgebra.of (Coeff p e) (Plane p ⧸ U.toSubgroup)
    (congrArg (· ^ (p^k)) (stage_red_ge e U g)).trans
      ((map_pow ι _ _).symm.trans ((congrArg ι hk).trans (map_one _)))

theorem stage_nilpotent (g : Plane p) :
    ∃ n : ℕ, (reduceStage e U (ge g) - 1)^n = 0 :=
  (stage_power e U g).elim fun k hk =>
    (power_radical _ (stage_exponent e U) k).imp fun _ hn =>
      zero_dvd_iff.mp ((sub_eq_zero.mpr hk) ▸ hn)

theorem stage_bound : ∃ n, MvPolynomial.idealOfVars Bool (Coeff p e) ^ n ≤
    RingHom.ker (redEval e U) :=
  Ideal.exists_pow_le_of_le_radical_of_fg
    (Ideal.span_le.mpr fun _ ⟨s,hs⟩ => hs ▸
      (stage_nilpotent e U (axis p s)).elim fun n hn =>
        ⟨n,RingHom.mem_ker.mpr
          ((map_pow _ _ _).trans ((congrArg (· ^ n) (redEval_X e U s)).trans hn))⟩)
    (Ideal.fg_of_isNoetherianRing _)

theorem approx_two (V : OpenNormal p) (z : Complete p) :
    ∃ P, z.val U = (realize p P).val U ∧ z.val V = (realize p P).val V :=
  (poly_mod (U ⊓ V) z).imp fun P h =>
    ⟨CompletedMaps.coarser (x := z) (y := realize p P) (inf_le_left (a := U) (b := V)) h,
     CompletedMaps.coarser (x := z) (y := realize p P) (inf_le_right (a := U) (b := V)) h⟩

theorem vanish_stage (z : Complete p) (hz : rho p e z = 0) : reduceStage e U z = 0 :=
  (stage_bound e U).elim fun n hn =>
    (approx_two U (grid (e*n)) z).elim fun P h =>
      (congrArg (MonoidAlgebra.mapRingHom _ (PadicInt.toZModPow e)) h.1).trans
        ((red_on_poly e U P).trans (RingHom.mem_ker.mp
          (hn ((MvPolynomial.mem_pow_idealOfVars_iff' _ _).mpr fun i hi =>
            (MvPolynomial.coeff_map _ _ i).trans
              ((low_realize e n P h.2 i hi).symm.trans
                ((congrArg (coeff i) hz).trans (map_zero _)))))))

theorem rho_ext {x y : Complete p} (h : ∀ e, rho p e x = rho p e y) : x = y :=
  Subtype.ext (funext fun U => stage_red_ext U fun e =>
    sub_eq_zero.mp ((map_sub _ _ _).symm.trans
      (vanish_stage e U _ ((map_sub _ _ _).trans (sub_eq_zero.mpr (h e))))))

end

end PlaneAlgebra
