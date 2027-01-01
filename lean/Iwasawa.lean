module

public import StageApproximation

/-!
# Integral Iwasawa isomorphism on the p-adic plane
-/

@[expose] public section

namespace PlaneAlgebra
noncomputable section
open scoped TensorProduct
open AllOrders OMA.S_mo_300445
open scoped MvPowerSeries.WithPiTopology Topology
open MvPowerSeries Filter
variable {p : ℕ} [hp : Fact p.Prime]

theorem cluster {X : Type} [TopologicalSpace X] [CompactSpace X] (f : ℕ → X) :
    ∃ x, MapClusterPt x atTop f :=
  (isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℕ)) (u := f)
    (le_principal_iff.mpr univ_mem)).imp fun _ hx => hx.2

theorem near_residue {X : Type} [TopologicalSpace X] (f : X → ℤ_[p])
    (hc : Continuous f) (x : X) (e : ℕ) :
    ∀ᶠ y in 𝓝 x, PadicInt.toZModPow e (f y) = PadicInt.toZModPow e (f x) :=
  Filter.Eventually.mono ((open_vec (p := p) e).preimage
    (hc.sub (continuous_const (y := f x))) |>.mem_nhds
      (show f x - f x ∈ vecIdeal e from (sub_self (f x)).symm ▸ (vecIdeal e).zero_mem))
    fun y hy => sub_eq_zero.mp ((map_sub (PadicInt.toZModPow e) (f y) (f x)).symm.trans
      (RingHom.mem_ker.mp (show f y - f x ∈ RingHom.ker (PadicInt.toZModPow e) from
        (PadicInt.ker_toZModPow (p := p) e).symm ▸ hy)))

theorem as_series (f : Index → ℤ_[p]) (i : Index) : coeff i (show Integral p from f) = f i := rfl

theorem map_graph (z : Complete p) : ∃ f : Integral p, ∀ e, rho p e z = red p e f :=
  let P (m : ℕ) := (poly_mod (grid m) z).choose
  let u (m : ℕ) (i : Index) := (P m).coeff i
  (cluster u).elim fun f hf => ⟨f, fun e => MvPowerSeries.ext fun i =>
    let n := i.degree + 1
    let ha := hf.frequently (near_residue _ (continuous_apply i) f e)
    (ha.and_eventually (eventually_ge_atTop (e*n))).exists.elim fun m hm =>
      let h := CompletedMaps.coarser (x := z) (y := realize p (P m))
        (grid_mono (p := p) hm.2) (poly_mod (grid m) z).choose_spec
      (low_realize e n (P m) h i (Nat.lt_succ_self _)).trans
        (hm.1.trans (MvPowerSeries.coeff_map (PadicInt.toZModPow e) i f).symm)⟩

def formal (p : ℕ) [Fact p.Prime] : Complete p → Integral p :=
  fun z => (map_graph z).choose

theorem reduce_formal (z : Complete p) (e : ℕ) :
    red p e (formal p z) = rho p e z := ((map_graph z).choose_spec e).symm

def presentation (p : ℕ) [Fact p.Prime] : Complete p →ₐ[ℤ_[p]] Integral p where
  toFun := formal p
  map_zero' := red_ext fun e =>
    (reduce_formal _ e).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := red_ext fun e =>
    (reduce_formal _ e).trans ((map_one _).trans (map_one _).symm)
  map_add' x y := red_ext fun e =>
    (reduce_formal _ e).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) (reduce_formal x e).symm (reduce_formal y e).symm).trans
        (map_add _ _ _).symm))
  map_mul' x y := red_ext fun e =>
    (reduce_formal _ e).trans ((map_mul _ _ _).trans
      ((congrArg₂ (· * ·) (reduce_formal x e).symm (reduce_formal y e).symm).trans
        (map_mul _ _ _).symm))
  commutes' b := red_ext fun e =>
    (reduce_formal _ e).trans ((rho_scalar e b).trans (MvPowerSeries.map_C _ _).symm)

theorem faithful : Function.Injective (presentation p) :=
  fun x y h => rho_ext fun e => (reduce_formal x e).symm.trans
    ((congrArg (red p e) h).trans (reduce_formal y e))

theorem on_poly (P : Poly p) : presentation p (realize p P) = (P : Integral p) :=
  red_ext fun e => (reduce_formal _ e).trans (rho_realize e P)

theorem scalar_divisible (e : ℕ) {a b : ℤ_[p]}
    (h : PadicInt.toZModPow e a = PadicInt.toZModPow e b) : (p : ℤ_[p])^e ∣ a - b :=
  Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow (p := p) e) ▸
    (show a-b ∈ RingHom.ker (PadicInt.toZModPow e) from RingHom.mem_ker.mpr
      ((map_sub _ _ _).trans (sub_eq_zero.mpr h))))

theorem stage_divisible (e : ℕ) (U : OpenNormal p) (a b : Stage ℤ_[p] U)
    (h : ∀ i, PadicInt.toZModPow e (coord U a i) = PadicInt.toZModPow e (coord U b i)) :
    ∃ z : Stage ℤ_[p] U, a-b = (p : ℤ_[p])^e • z :=
  let v : Fib U := fun i => (scalar_divisible e (h i)).choose
  ⟨(coord U).symm v, (coord U).injective
    ((map_sub _ _ _).trans ((funext fun i => (scalar_divisible e (h i)).choose_spec).trans
      ((congrArg (((p : ℤ_[p])^e) • ·) ((coord U).apply_symm_apply v).symm).trans
        (map_smul _ _ _).symm)))⟩

theorem killed_digit (e n : ℕ) : digit p e n ((p : ℤ_[p])^e) = 0 :=
  (map_pow _ _ _).trans
    ((congrArg (· ^ e) (map_natCast (digit p e n) p)).trans
      ((congrArg (· ^ e) (map_natCast (pr p e n) p).symm).trans
        ((map_pow _ _ _).symm.trans ((congrArg (pr p e n) (series_char p e)).trans (map_zero _)))))

theorem eval_divisible (e n : ℕ) (a b : Complete p)
    (h : ∀ i, PadicInt.toZModPow e (pack a (grid (e*n)) i) =
      PadicInt.toZModPow e (pack b (grid (e*n)) i)) :
    finiteEv p e n a = finiteEv p e n b :=
  let U := grid (p := p) (e*n)
  let F := evaluateStage p e n
  (stage_divisible e U (a.val U) (b.val U) h).elim fun z hz =>
    sub_eq_zero.mp ((map_sub F _ _).symm.trans
      ((congrArg F (hz.trans (Algebra.smul_def _ z))).trans
        ((map_mul F _ _).trans ((congrArg (· * F z)
          ((evScalar p e n _).trans (killed_digit e n))).trans (zero_mul _)))))

abbrev Ambient (p : ℕ) [Fact p.Prime] := ℤ_[p] × Bundle p

def embed (z : Complete p) : Ambient p := (0,pack z)

theorem compatible_cluster {u : ℕ → Complete p} {x : Ambient p}
    (hx : MapClusterPt x atTop (embed ∘ u)) (U V : OpenNormal p) (h : U ≤ V) :
    transition ℤ_[p] h ((coord U).symm (x.2 U)) = (coord V).symm (x.2 V) :=
  (coord V).injective
    (((isClosed_eq (continuous_coord_map (transition ℤ_[p] h).toLinearMap)
      ((continuous_apply V).comp continuous_snd)).mem_of_mapClusterPt hx
        (Eventually.of_forall fun n =>
          (congrArg (fun y => coord V (transition ℤ_[p] h y))
            ((coord U).symm_apply_apply ((u n).val U))).trans
            (congrArg (coord V) ((u n).property U V h)))).trans
      ((coord V).apply_symm_apply _).symm)

theorem limit_exists (u : ℕ → Complete p) :
    ∃ z : Complete p, ∀ e n N : ℕ, ∃ r, N ≤ r ∧ finiteEv p e n (u r) = finiteEv p e n z :=
  (cluster (embed ∘ u)).elim fun x hx =>
    let z : Complete p := ⟨fun U => (coord U).symm (x.2 U),compatible_cluster hx⟩
    ⟨z,fun e n N =>
      let U := grid (p := p) (e*n)
      let h : ∀ᶠ y in 𝓝 x, ∀ i, PadicInt.toZModPow e (y.2 U i) = PadicInt.toZModPow e (x.2 U i) :=
        eventually_all.mpr fun i =>
          near_residue _ ((continuous_apply i).comp ((continuous_apply U).comp continuous_snd)) x e
      ((hx.frequently h).and_eventually (eventually_ge_atTop N)).exists.imp fun r hr =>
        ⟨hr.2,eval_divisible e n (u r) z fun i =>
          (hr.1 i).trans (congrArg (PadicInt.toZModPow e)
            (congrFun ((coord U).apply_symm_apply (x.2 U)).symm i))⟩⟩

theorem full : Function.Surjective (presentation p) :=
  fun f =>
    let u (r : ℕ) := realize p (truncTotal r f)
    (limit_exists u).elim fun z hz => ⟨z,red_ext fun e =>
      (reduce_formal z e).trans (MvPowerSeries.ext fun i =>
        let n := i.degree + 1
        (hz e n n).elim fun r hr =>
          (low_rho e n hr.2.symm i (Nat.lt_succ_self _)).trans
            ((low_realize e n (truncTotal r f) (z := u r) rfl i (Nat.lt_succ_self _)).trans
              ((congrArg (PadicInt.toZModPow e) (coeff_truncTotal f hr.1)).trans
                (MvPowerSeries.coeff_map _ _ _).symm)))⟩

/-- The integral power series isomorphism in Section 2.1. -/
def iwasawa (p : ℕ) [Fact p.Prime] : Complete p ≃ₐ[ℤ_[p]] Integral p :=
  AlgEquiv.ofBijective (presentation p) ⟨faithful,full⟩

theorem iwasawa_axis (s : Bool) : iwasawa p (ge (axis p s)) = 1 + X s :=
  red_ext fun e => (reduce_formal _ e).trans
    ((rho_axis e s).trans ((congrArg₂ (· + ·) (map_one (red p e)).symm
        (MvPowerSeries.map_X (PadicInt.toZModPow e) s).symm).trans (map_add _ _ _).symm))

theorem iwasawa_sample (i j : ℕ) :
    iwasawa p (ge (hor i * ver j)) =
      (1 + X false : Integral p)^i * (1 + X true : Integral p)^j := by
  rw [hor_nat,ver_nat,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,
    show iwasawa p (ge (hor 1)) = 1 + X false from iwasawa_axis false,
    show iwasawa p (ge (ver 1)) = 1 + X true from iwasawa_axis true]

theorem coefficient_control (i : Index) (e : ℕ) {x y : Complete p}
    (h : x.val (grid (e*(i.degree+1))) = y.val (grid (e*(i.degree+1)))) :
    ‖coeff i (iwasawa p x) - coeff i (iwasawa p y)‖ ≤ (p:ℝ)^(-(e:ℤ)) :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ e).mpr (Ideal.mem_span_singleton.mpr
    (scalar_divisible e
      ((MvPowerSeries.coeff_map (PadicInt.toZModPow e) i (formal p x)).symm.trans
        ((congrArg (coeff i) (reduce_formal x e)).trans
          ((low_rho e (i.degree+1) (a := x) (b := y) (congrArg (evaluateStage p e _) h)
            i (Nat.lt_succ_self _)).trans
            ((congrArg (coeff i) (reduce_formal y e).symm).trans
              (MvPowerSeries.coeff_map _ _ _)))))))

theorem contract_bound (p : ℕ) [h : Fact p.Prime] :
    Tendsto (fun e : ℕ => (p:ℝ)^(-(e:ℤ))) atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast h.out.one_lt))

theorem stage_near (g : Plane p) (U : OpenNormal p) :
    ∀ᶠ y in 𝓝 g, (ge y).val U = (ge g).val U :=
  letI := QuotientGroup.discreteTopology (N := U.toSubgroup) U.toOpenSubgroup.isOpen
  ((QuotientGroup.continuous_mk (N := U.toSubgroup)).continuousAt (x := g)
    |>.eventually (isOpen_discrete ({(g : Plane p ⧸ U.toSubgroup)} : Set _)
      |>.mem_nhds (Set.mem_singleton _)) |>.mono fun y h =>
        congrArg (MonoidAlgebra.of ℤ_[p] _) (show (y : Plane p ⧸ U.toSubgroup) = ↑g from h))

theorem continuous_character (i : Index) :
    Continuous fun g : Plane p => coeff i (iwasawa p (ge g)) :=
  continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun _ε hε =>
    ((contract_bound p).eventually (gt_mem_nhds hε)).exists.elim fun e he =>
      (stage_near g (grid (e*(i.degree+1)))).mono fun y h =>
        (dist_eq_norm_sub _ _).trans_lt ((coefficient_control i e (x := ge y) (y := ge g) h).trans_lt he)

/-- Coefficientwise limit for arbitrary simultaneous natural approximations,
so the character has the normalization used for the binomial powers. -/
theorem power_limit {a b : ℤ_[p]} {u v : ℕ → ℕ}
    (ha : Tendsto (fun i => (u i : ℤ_[p])) atTop (𝓝 a))
    (hb : Tendsto (fun i => (v i : ℤ_[p])) atTop (𝓝 b)) (d : Index) :
    Tendsto (fun i => coeff d ((1 + X false : Integral p)^u i *
        (1 + X true : Integral p)^v i))
      atTop (𝓝 (coeff d (iwasawa p (ge (Multiplicative.ofAdd (a,b)))))) :=
  ((continuous_character d).continuousAt.tendsto.comp
    (show Tendsto (fun i => hor (p := p) (u i) * ver (p := p) (v i)) atTop
      (𝓝 (Multiplicative.ofAdd (a,b))) from by
        simpa only [hor,ver,← ofAdd_add,Prod.mk_add_mk,add_zero,zero_add]
          using (show Tendsto (fun i => Multiplicative.ofAdd ((u i : ℤ_[p]), (v i : ℤ_[p])))
            atTop (𝓝 (Multiplicative.ofAdd (a,b))) from ha.prodMk_nhds hb))).congr'
    (Eventually.of_forall fun i => congrArg (coeff d) (iwasawa_sample (u i) (v i)))

theorem formal_statement (p : ℕ) [Fact p.Prime] :
    ∃ F : Complete p ≃ₐ[ℤ_[p]] MvPowerSeries Bool ℤ_[p],
      F (groupElement ℤ_[p] (Multiplicative.ofAdd ((1 : ℤ_[p]),(0 : ℤ_[p])))) = 1 + X false ∧
      F (groupElement ℤ_[p] (Multiplicative.ofAdd ((0 : ℤ_[p]),(1 : ℤ_[p])))) = 1 + X true ∧
      ∀ d, Continuous (fun g : Plane p => coeff d (F (groupElement ℤ_[p] g))) :=
  ⟨iwasawa p,iwasawa_axis false,iwasawa_axis true,continuous_character⟩

end

end PlaneAlgebra
