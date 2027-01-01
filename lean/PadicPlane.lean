module

public import PrimeCharacters

/-!
# The completed group algebra on the p-adic plane
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct
noncomputable section
open OMA.S_mo_300445 Topology Filter
open scoped Padic TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Plane (p : ℕ) [Fact p.Prime] := Multiplicative (ℤ_[p] × ℤ_[p])
abbrev Complete (p : ℕ) [Fact p.Prime] := ↥(Completed ℤ_[p] (Plane p))

noncomputable def hor (a : ℤ_[p]) : (Plane p) := Multiplicative.ofAdd (a,0)
noncomputable def ver (a : ℤ_[p]) : (Plane p) := Multiplicative.ofAdd (0,a)

theorem hor_add (a b : ℤ_[p]) : hor (a+b) = hor a * hor b := by
  change Multiplicative.ofAdd (a+b,0) = Multiplicative.ofAdd ((a,0)+(b,0) : ℤ_[p] × ℤ_[p])
  simp
theorem ver_add (a b : ℤ_[p]) : ver (a+b) = ver a * ver b := by
  change Multiplicative.ofAdd (0,a+b) = Multiplicative.ofAdd ((0,a)+(0,b) : ℤ_[p] × ℤ_[p])
  simp

theorem tdisc : TotallyDisconnectedSpace (Plane p) := by
  change TotallyDisconnectedSpace (ℤ_[p] × ℤ_[p])
  infer_instance

theorem contractD (a : ℤ_[p]) :
    Tendsto (fun n : ℕ => (p^n : ℕ) • a) atTop (𝓝 0) := by
  have h : ‖(p:ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hh := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const a
  simpa only [zero_mul,nsmul_eq_mul,Nat.cast_pow] using hh

theorem contractG (g : (Plane p)) :
    Tendsto (fun n : ℕ => g^(p^n)) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (g^(p^n)).toAdd) atTop (𝓝 (0 : ℤ_[p] × ℤ_[p]))
  simp only [toAdd_pow]
  exact (contractD g.toAdd.1).prodMk_nhds (contractD g.toAdd.2)

theorem pro_p (U : OpenNormalSubgroup (Plane p)) : IsPGroup p ((Plane p) ⧸ U.toSubgroup) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n,hn⟩ := ((contractG g).eventually (U.toOpenSubgroup.isOpen.mem_nhds
    (show 1 ∈ U.toOpenSubgroup from U.one_mem))).exists
  refine ⟨n,?_⟩
  change (QuotientGroup.mk' U.toSubgroup g)^(p^n) = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hn

noncomputable def six (m : ℕ) (a b c d : ℤ_[p]) : Set (Plane p) :=
  {hor 1,ver 1,hor (a*(m : ℤ_[p])),hor (c*(m : ℤ_[p])),hor a * ver (-b),hor c * ver (-d)}

noncomputable def gamma (m : ℕ) (a b c d : ℤ_[p]) : Subgroup (Plane p) :=
  Subgroup.closure (six m a b c d)

theorem gamma_fg (m : ℕ) (a b c d : ℤ_[p]) : Group.FG (gamma m a b c d) := by
  apply (Group.fg_iff_subgroup_fg _).mpr
  exact (Subgroup.fg_iff _).mpr ⟨six m a b c d,rfl,by unfold six; simp⟩

theorem hor_nat (m : ℕ) : hor (p := p) m = hor 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,pow_zero]; rfl
  | succ m ih => rw [Nat.cast_succ,hor_add,ih,pow_succ]
theorem ver_nat (m : ℕ) : ver (p := p) m = ver 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,pow_zero]; rfl
  | succ m ih => rw [Nat.cast_succ,ver_add,ih,pow_succ]

theorem gamma_dense (m : ℕ) (a b c d : ℤ_[p]) : Dense (gamma m a b c d : Set (Plane p)) := by
  have hd : DenseRange (fun n : ℕ => (n:ℤ_[p])) := PadicInt.denseRange_natCast
  have h : DenseRange (fun t : ℕ × ℕ => Multiplicative.ofAdd ((t.1:ℤ_[p]),(t.2:ℤ_[p]))) :=
    hd.prodMap hd
  refine Dense.mono ?_ h
  rintro _ ⟨⟨k,n⟩,rfl⟩
  have hx : hor 1 ∈ gamma m a b c d := Subgroup.subset_closure (by simp [six])
  have hy : ver 1 ∈ gamma m a b c d := Subgroup.subset_closure (by simp [six])
  have hxy := (gamma m a b c d).mul_mem ((gamma m a b c d).pow_mem hx k)
    ((gamma m a b c d).pow_mem hy n)
  rw [← hor_nat,← ver_nat] at hxy
  have e : hor k * ver n = Multiplicative.ofAdd ((k:ℤ_[p]),(n:ℤ_[p])) := by
    rw [hor,ver,← ofAdd_add]
    simp
  rw [e] at hxy
  exact hxy

noncomputable def ge : (Plane p) →* (Complete p) where
  toFun := groupElement ℤ_[p]
  map_one' := by
    apply Subtype.ext
    funext U
    change (MonoidAlgebra.of _ _) (QuotientGroup.mk' U.toSubgroup 1) = 1
    rw [map_one,map_one]
  map_mul' a b := by
    apply Subtype.ext
    funext U
    change (MonoidAlgebra.of _ _) (QuotientGroup.mk' U.toSubgroup (a*b)) = _
    rw [map_mul,map_mul]
    rfl

theorem ge_hor : Powers (fun a : ℤ_[p] => ge (hor a)) :=
  ⟨ge.map_one,fun a b => by rw [hor_add,map_mul]⟩
theorem ge_ver : Powers (fun a : ℤ_[p] => ge (ver a)) :=
  ⟨ge.map_one,fun a b => by rw [ver_add,map_mul]⟩

abbrev Zsix := Multiplicative (Fin 6 → ℤ)

/-- The six integer exponents in the order of the generators defining gamma. -/
noncomputable def word (m : ℕ) (a b c d : ℤ_[p]) : Zsix →* (Plane p) where
  toFun v :=
    hor 1 ^ v.toAdd 0 * ver 1 ^ v.toAdd 1 *
    hor (a*(m : ℤ_[p])) ^ v.toAdd 2 * hor (c*(m : ℤ_[p])) ^ v.toAdd 3 *
    (hor a * ver (-b)) ^ v.toAdd 4 * (hor c * ver (-d)) ^ v.toAdd 5
  map_one' := by simp
  map_mul' v w := by
    simp [zpow_add]
    ac_rfl

theorem word_injective {m : ℕ} (hm : 0 < m) {a b c d : ℤ_[p]} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Function.Injective (word m a b c d) := by
  rw [injective_iff_map_eq_one]
  intro v hv
  have h := congrArg (fun g : (Plane p) => g.toAdd) hv
  simp [word, hor, ver, zsmul_eq_mul] at h
  have hy := no_relation hd hb (i := v.toAdd 1) (j := -v.toAdd 5) (k := -v.toAdd 4)
    (by simpa only [Int.cast_neg, neg_mul, add_right_comm] using h.2)
  simp only [neg_eq_zero] at hy
  have hx := no_relation hc ha (i := v.toAdd 0)
    (j := v.toAdd 3 * m) (k := v.toAdd 2 * m)
    (by simpa [hy.2.1, hy.2.2, mul_assoc, mul_comm (m : ℤ_[p]), add_right_comm] using h.1)
  simp only [mul_eq_zero, Nat.cast_eq_zero, hm.ne', or_false] at hx
  apply Multiplicative.toAdd.injective
  funext i
  change v.toAdd i = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem word_range (m : ℕ) (a b c d : ℤ_[p]) : (word m a b c d).range = gamma m a b c d := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp only [word, MonoidHom.coe_mk, OneHom.coe_mk]
    repeat' apply Subgroup.mul_mem
    all_goals apply Subgroup.zpow_mem
    all_goals apply Subgroup.subset_closure
    all_goals simp [six]
  · apply (Subgroup.closure_le _).mpr
    simp only [six, Set.insert_subset_iff, Set.singleton_subset_iff]
    let e := fun i : Fin 6 => Multiplicative.ofAdd (fun j : Fin 6 => if j = i then (1 : ℤ) else 0)
    refine ⟨⟨e 0, ?_⟩, ⟨e 1, ?_⟩, ⟨e 2, ?_⟩, ⟨e 3, ?_⟩, ⟨e 4, ?_⟩, ⟨e 5, ?_⟩⟩
    all_goals simp [word, e]

/-- The chosen dense subgroup is abstractly free abelian of rank six. -/
theorem gamma_rank {m : ℕ} (hm : 0 < m) {a b c d : ℤ_[p]} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Nonempty (Zsix ≃* gamma m a b c d) :=
  ⟨(MonoidHom.ofInjective (word_injective hm hc hd ha hb)).trans
    (MulEquiv.subgroupCongr (word_range m a b c d))⟩

structure IntegralAxis {S : Type} [CommRing S] (f : ℤ_[p] → S) : Prop where
  law : Powers f
  divides : ∀ a, f 1 - 1 ∣ f a - 1

abbrev OpenNormal (p : ℕ) [Fact p.Prime] := OpenNormalSubgroup (Plane p)
abbrev Fib (U : (OpenNormal p)) := ((Plane p) ⧸ U.toSubgroup) → ℤ_[p]
abbrev Bundle (p : ℕ) [Fact p.Prime] := (U : (OpenNormal p)) → Fib U

noncomputable def coord (U : (OpenNormal p)) : Stage ℤ_[p] U ≃ₗ[ℤ_[p]] Fib U :=
  (MonoidAlgebra.coeffLinearEquiv ℤ_[p]).trans (Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] _)

noncomputable def pack (w : (Complete p)) : (Bundle p) := fun U => coord U (w.val U)

theorem continuous_coord_map {U V : (OpenNormal p)} (L : Stage ℤ_[p] U →ₗ[ℤ_[p]] Stage ℤ_[p] V) :
    Continuous (fun w : ℤ_[p] × (Bundle p) => coord V (L ((coord U).symm (w.2 U)))) :=
  ((coord V).toLinearMap.comp (L.comp (coord U).symm.toLinearMap)).continuous_on_pi.comp
    ((continuous_apply U).comp continuous_snd)

theorem continuous_ge {path : ℤ_[p] → (Plane p)} (hc : Continuous path) (U : (OpenNormal p)) :
    Continuous (fun w : ℤ_[p] × (Bundle p) => coord U ((ge (path w.1)).val U)) := by
  have h : Continuous (fun a : (Plane p) ⧸ U.toSubgroup => coord U (MonoidAlgebra.of ℤ_[p] _ a)) :=
    continuous_of_discreteTopology
  exact h.comp (QuotientGroup.continuous_mk.comp (hc.comp continuous_fst))

theorem closed_range_mult {path : ℤ_[p] → (Plane p)} (hc : Continuous path) (b : (Complete p)) :
    IsClosed {a | b ∣ ge (path a)-1} := by
  let P : Set (ℤ_[p] × (Bundle p)) := {w | ∀ (U V : (OpenNormal p)) (h : U ≤ V),
    coord V (transition ℤ_[p] h ((coord U).symm (w.2 U))) = w.2 V}
  let Q : Set (ℤ_[p] × (Bundle p)) := {w | ∀ U : (OpenNormal p),
    coord U (b.val U * (coord U).symm (w.2 U)) =
      coord U ((ge (path w.1)).val U) - coord U 1}
  have hp : IsClosed P := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun h =>
      isClosed_eq (continuous_coord_map (transition ℤ_[p] h).toLinearMap)
        ((continuous_apply V).comp continuous_snd)
  have hq : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq
      (continuous_coord_map (LinearMap.mulLeft ℤ_[p] (b.val U)))
      ((continuous_ge hc U).sub continuous_const)
  have he : {a | b ∣ ge (path a)-1} = Prod.fst '' (P ∩ Q) := by
    ext a
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨(a,pack z),⟨?_,?_⟩,rfl⟩
      · intro U V h
        change coord V (transition ℤ_[p] h ((coord U).symm (coord U (z.val U)))) =
          coord V (z.val V)
        rw [LinearEquiv.symm_apply_apply,z.property U V h]
      · intro U
        have e := congrArg (fun t : (Complete p) => t.val U) hz
        change (ge (path a)).val U - 1 = b.val U * z.val U at e
        change coord U (b.val U * (coord U).symm (coord U (z.val U))) =
          coord U ((ge (path a)).val U) - coord U 1
        rw [LinearEquiv.symm_apply_apply,← e,map_sub]
    · rintro ⟨⟨a,u⟩,⟨hp',hq'⟩,rfl⟩
      have hu : ∀ (U V : (OpenNormal p)) (h : U ≤ V), transition ℤ_[p] h ((coord U).symm (u U)) =
          (coord V).symm (u V) := by
        intro U V h
        apply (coord V).injective
        rw [LinearEquiv.apply_symm_apply]
        exact hp' U V h
      refine ⟨(⟨(fun U => (coord U).symm (u U)),hu⟩ : (Complete p)),?_⟩
      apply Subtype.ext
      funext U
      change (ge (path a)).val U - 1 = b.val U * (coord U).symm (u U)
      apply (coord U).injective
      rw [map_sub]
      exact (hq' U).symm
  rw [he]
  exact ((hp.inter hq).isCompact.image continuous_fst).isClosed

theorem integral_axis {path : ℤ_[p] → (Plane p)} (hc : Continuous path) (h : Powers (fun a => ge (path a))) :
    IntegralAxis (fun a => ge (path a)) := by
  refine ⟨h,fun a => ?_⟩
  have hr : DenseRange (Nat.cast : ℕ → ℤ_[p]) := PadicInt.denseRange_natCast
  refine hr.induction_on (p := fun a => ge (path 1)-1 ∣ ge (path a)-1)
    a (closed_range_mult hc _) (fun n => ?_)
  have he : ge (path n) = ge (path 1) ^ n := power_nat h n
  rw [he]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (ge (path 1)) 1 n

theorem int_hor : IntegralAxis (fun a : ℤ_[p] => ge (hor a)) :=
  integral_axis (continuous_id.prodMk continuous_const) ge_hor

theorem int_ver : IntegralAxis (fun a : ℤ_[p] => ge (ver a)) :=
  integral_axis (continuous_const.prodMk continuous_id) ge_ver

noncomputable def cutJet {S : Type} [CommRing S] [Algebra ℤ_[p] S]
    (x : S) (n : ℕ) (c : ℕ → ℤ_[p]) : S :=
  ∑ i ∈ Finset.range n, c i • x^i

theorem jet_nat {S : Type} [CommRing S] [Algebra ℤ_[p] S] (s : S) (n m : ℕ) :
    (s-1)^n ∣ s^m - cutJet (s-1) n (fun i => (m.choose i : ℤ_[p])) := by
  let x := s-1
  let f : ℕ → S := fun i => (m.choose i : S) * x^i
  have h : s^m = ∑ i ∈ Finset.range (m+1), f i := by
    conv_lhs => rw [show s = x+1 by exact (sub_add_cancel s 1).symm, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow,mul_one,mul_comm]
  have u : cutJet x n (fun i => (m.choose i : ℤ_[p])) = ∑ i ∈ Finset.range n, f i := by
    simp only [cutJet,Algebra.smul_def,map_natCast,f]
  change x^n ∣ s^m - cutJet x n _
  rw [u,h]
  rcases le_total n (m+1) with hl|hl
  · rw [← Finset.sum_range_add_sum_Ico f hl,add_sub_cancel_left]
    exact Finset.dvd_sum (fun i hi => dvd_mul_of_dvd_right
      (pow_dvd_pow x (Finset.mem_Ico.mp hi).1) _)
  · have hs : ∑ i ∈ Finset.range (m+1), f i = ∑ i ∈ Finset.range n, f i := by
      refine Finset.sum_subset (Finset.range_mono hl) ?_
      intro i _ hi
      have hg : m < i := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
      simp [f,Nat.choose_eq_zero_of_lt hg]
    rw [hs,sub_self]
    exact dvd_zero _

noncomputable def atStage (U : (OpenNormal p)) : (Complete p) →ₐ[ℤ_[p]] Stage ℤ_[p] U where
  toFun z := z.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem jet_coord (U : (OpenNormal p)) (x : (Complete p)) (n : ℕ) (c : ℕ → ℤ_[p]) :
    coord U ((cutJet x n c).val U) =
      ∑ i ∈ Finset.range n, c i • coord U ((x^i).val U) := by
  change coord U (atStage U (cutJet x n c)) =
    ∑ i ∈ Finset.range n, c i • coord U (atStage U (x^i))
  simp only [cutJet,map_sum,map_smul]

abbrev JetSpace (p : ℕ) [Fact p.Prime] := (ℤ_[p] × (Bundle p)) × (ℕ → ℤ_[p])

theorem jet_cont (U : (OpenNormal p)) (x : (Complete p)) (n : ℕ) :
    Continuous (fun w : (JetSpace p) => coord U ((cutJet x n w.2).val U)) := by
  simp only [jet_coord]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul continuous_const

set_option maxHeartbeats 560000 in
theorem jet_closed {path : ℤ_[p] → (Plane p)} (hc : Continuous path) (x : (Complete p)) (n : ℕ) :
    IsClosed {a | ∃ c : ℕ → ℤ_[p], x^n ∣ ge (path a)-cutJet x n c} := by
  let P : Set (JetSpace p) := {w | ∀ (U V : (OpenNormal p)) (h : U ≤ V),
    coord V (transition ℤ_[p] h ((coord U).symm (w.1.2 U))) = w.1.2 V}
  let Q : Set (JetSpace p) := {w | ∀ U : (OpenNormal p),
    coord U ((x^n).val U * (coord U).symm (w.1.2 U)) =
      coord U ((ge (path w.1.1)).val U) - coord U ((cutJet x n w.2).val U)}
  have hp : IsClosed P := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun h =>
      isClosed_eq ((continuous_coord_map (transition ℤ_[p] h).toLinearMap).comp continuous_fst)
        (((continuous_apply V).comp continuous_snd).comp continuous_fst)
  have hq : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq
      ((continuous_coord_map (LinearMap.mulLeft ℤ_[p] ((x^n).val U))).comp continuous_fst)
      (((continuous_ge hc U).comp continuous_fst).sub (jet_cont U x n))
  have he : {a | ∃ c : ℕ → ℤ_[p], x^n ∣ ge (path a)-cutJet x n c} =
      (fun w : (JetSpace p) => w.1.1) '' (P ∩ Q) := by
    ext a
    constructor
    · rintro ⟨c,z,hz⟩
      refine ⟨((a,pack z),c),⟨?_,?_⟩,rfl⟩
      · intro U V h
        change coord V (transition ℤ_[p] h ((coord U).symm (coord U (z.val U)))) =
          coord V (z.val V)
        rw [LinearEquiv.symm_apply_apply,z.property U V h]
      · intro U
        have e := congrArg (fun t : (Complete p) => t.val U) hz
        change (ge (path a)).val U - (cutJet x n c).val U = (x^n).val U * z.val U at e
        change coord U ((x^n).val U * (coord U).symm (coord U (z.val U))) =
          coord U ((ge (path a)).val U) - coord U ((cutJet x n c).val U)
        rw [LinearEquiv.symm_apply_apply,← e,map_sub]
    · rintro ⟨⟨⟨a,u⟩,c⟩,⟨hp',hq'⟩,rfl⟩
      have hu : ∀ (U V : (OpenNormal p)) (h : U ≤ V), transition ℤ_[p] h ((coord U).symm (u U)) =
          (coord V).symm (u V) := by
        intro U V h
        apply (coord V).injective
        rw [LinearEquiv.apply_symm_apply]
        exact hp' U V h
      refine ⟨c,(⟨(fun U => (coord U).symm (u U)),hu⟩ : (Complete p)),?_⟩
      apply Subtype.ext
      funext U
      change (ge (path a)).val U - (cutJet x n c).val U = (x^n).val U * (coord U).symm (u U)
      apply (coord U).injective
      rw [map_sub]
      exact (hq' U).symm
  rw [he]
  exact ((hp.inter hq).isCompact.image (continuous_fst.comp continuous_fst)).isClosed

def JetAxis {S : Type} [CommRing S] [Algebra ℤ_[p] S] (f : ℤ_[p] → S) : Prop :=
  ∀ (a : ℤ_[p]) (n : ℕ), ∃ (c : ℕ → ℤ_[p]) (u : S), f a-cutJet (f 1-1) n c = (f 1-1)^n*u

theorem has_jet {path : ℤ_[p] → (Plane p)} (hc : Continuous path) (h : Powers (fun a => ge (path a))) :
    JetAxis (fun a => ge (path a)) := by
  intro a n
  have hr : DenseRange (Nat.cast : ℕ → ℤ_[p]) := PadicInt.denseRange_natCast
  refine hr.induction_on (p := fun t => ∃ c, (ge (path 1)-1)^n ∣ ge (path t) - cutJet (ge (path 1)-1) n c)
    a (jet_closed hc _ _) (fun m => ?_)
  have he : ge (path m) = ge (path 1)^m := power_nat h m
  rw [he]
  exact ⟨_,jet_nat _ _ _⟩

theorem jets_hor : JetAxis (fun a : ℤ_[p] => ge (hor a)) :=
  has_jet (continuous_id.prodMk continuous_const) ge_hor
theorem jets_ver : JetAxis (fun a : ℤ_[p] => ge (ver a)) :=
  has_jet (continuous_const.prodMk continuous_id) ge_ver

noncomputable def vecIdeal (n : ℕ) : Ideal ℤ_[p] := Ideal.span {(p:ℤ_[p])^n}
theorem open_vec (n : ℕ) : IsOpen (vecIdeal (p := p) n : Set ℤ_[p]) := by
  have he : (vecIdeal (p := p) n : Set ℤ_[p]) = Metric.closedBall (0 : ℤ_[p]) ((p:ℝ)^(-(n:ℤ))) := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa [vecIdeal] using (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
  rw [he]
  have := hp.out.pos
  exact IsUltrametricDist.isOpen_closedBall _ (by positivity)

noncomputable def grid (n : ℕ) : (OpenNormal p) where
  carrier := {g | g.toAdd.1 ∈ vecIdeal n ∧ g.toAdd.2 ∈ vecIdeal n}
  one_mem' := ⟨Ideal.zero_mem _,Ideal.zero_mem _⟩
  mul_mem' := fun ha hb =>
    ⟨(vecIdeal n).add_mem ha.1 hb.1,(vecIdeal n).add_mem ha.2 hb.2⟩
  inv_mem' := fun ha => ⟨(vecIdeal n).neg_mem ha.1,(vecIdeal n).neg_mem ha.2⟩
  isOpen' := (open_vec (p := p) n).prod (open_vec (p := p) n)

theorem vec_mono {n m : ℕ} (h : m ≤ n) : vecIdeal (p := p) n ≤ vecIdeal m :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (pow_dvd_pow _ h))

theorem grid_mono {n m : ℕ} (h : m ≤ n) : grid (p := p) n ≤ grid m :=
  fun _ hg => ⟨vec_mono h hg.1,vec_mono h hg.2⟩

theorem appr_mod (n : ℕ) (x : ℤ_[p]) (a : ℕ) (ha : x-↑a ∈ vecIdeal n) :
    x.appr n ≡ a [MOD p^n] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact PadicInt.zmod_congr_of_sub_mem_span n x _ _ (PadicInt.appr_spec n x) ha

theorem appr_mem (n : ℕ) (x : ℤ_[p]) : x - ↑(x.appr n) ∈ vecIdeal n :=
  PadicInt.appr_spec n x

/-- The axis-aligned open subgroups form a cofinal system. -/
theorem grid_cofinal (U : OpenNormal p) : ∃ n, grid n ≤ U := by
  have hu : {x : ℤ_[p] × ℤ_[p] | Multiplicative.ofAdd x ∈ U} ∈ 𝓝 0 :=
    U.toOpenSubgroup.isOpen.mem_nhds U.one_mem
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hu
  have h : Tendsto (fun n : ℕ => (p : ℝ)^(-(n : ℤ))) atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p))
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  refine ⟨n, fun x hx => hU (a := x.toAdd) (Metric.mem_ball.mpr ?_)⟩
  simpa only [dist_zero_right, Prod.norm_def] using lt_of_le_of_lt
    (max_le ((PadicInt.norm_le_pow_iff_mem_span_pow x.toAdd.1 n).mpr hx.1)
      ((PadicInt.norm_le_pow_iff_mem_span_pow x.toAdd.2 n).mpr hx.2)) hn

end

end AllOrders
