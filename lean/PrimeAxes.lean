module

public import PrimeChoice

/-!
# Integral characters and jets at every prime

The compactness construction uses finite quotient coordinates at all open
normal subgroups. Jets are chosen separately at each order. No division
in a balanced tensor product is assumed. Adapted from the binary proof.
-/

@[expose] public section

namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
open PadicBalance (Usual)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
local notation "ONq" => OpenNormalSubgroup Gq

/-- No integer relation on 1, c, a with nonzero last coefficient. -/
def Avoid (c a : Dq) : Prop :=
  ∀ i j k : ℤ, (i : Dq) + j * c + k * a = 0 → k = 0

theorem usual_avoid (c : Dq) : Usual (Avoid c) := by
  let bad := fun i j k : ℤ => {a : Dq | (i : Dq) + j * c + k * a = 0 ∧ k ≠ 0}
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

theorem no_relation {c a : Dq} (hc : Avoid 0 c) (ha : Avoid c a)
    {i j k : ℤ} (h : (i : Dq) + j * c + k * a = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have hk := ha i j k h
  have hj : j = 0 := hc i 0 j (by simpa [hk] using h)
  simpa [hk, hj] using h

theorem many_pads : Uncountable Dq := by
  refine ⟨fun h => ?_⟩
  have : Countable Dq := h
  obtain ⟨a,b,hb⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : Dq => ({a} : Set Dq)) (fun _ => isClosed_singleton) (by ext; simp)
  have e : b = a := Set.mem_singleton_iff.mp (interior_subset hb)
  subst b
  have ho : IsOpen ({a} : Set Dq) := by
    have he : interior ({a} : Set Dq) = {a} :=
      Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hb)
    exact he ▸ (isOpen_interior : IsOpen (interior ({a} : Set Dq)))
  have ho' := ho.preimage (continuous_const.add continuous_id : Continuous (fun x : Dq => a + x))
  have hd : DiscreteTopology Dq := discreteTopology_of_isOpen_singleton_zero
    (by convert ho' using 1; ext; simp)
  have : Finite Dq := finite_of_compact_of_discrete
  have : Infinite Dq := Infinite.of_injective (Nat.cast : ℕ → Dq) Nat.cast_injective
  exact not_finite Dq

variable {A : Type} [CommRing A]

structure Powers (f : Dq → A) : Prop where
  zero : f 0 = 1
  add : ∀ a b, f (a+b) = f a * f b

theorem power_unit {f : Dq → A} (h : Powers f) (a : Dq) : IsUnit (f a) :=
  isUnit_iff_exists_inv.mpr ⟨f (-a),by rw [← h.add,add_neg_cancel,h.zero]⟩

theorem power_mul {f : Dq → A} (h : Powers f) (a : Dq) (n : ℕ) : f (a*(n : Dq)) = f a ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,h.add,ih,pow_succ]

theorem power_nat {f : Dq → A} (h : Powers f) (n : ℕ) : f n = f 1 ^ n := by
  simpa using power_mul h 1 n

theorem power_comap {E : Type} [CommRing E] {f : Dq → A} (h : Powers f) (q : A →+* E) :
    Powers (fun a => q (f a)) :=
  ⟨by rw [h.zero,map_one],fun a b => by rw [h.add,map_mul]⟩

theorem power_diff {f : Dq → A} (h : Powers f) (a b : Dq) :
    f a - f b = (f (a-b) - 1) * f b := by
  rw [sub_mul,one_mul,← h.add,sub_add_cancel]

variable {E : Type} [CommRing E]

noncomputable def dip (L R : A →+* E) (f : Dq → A) (a : Dq) : E := L (f a) * R (f (-a)) - 1

theorem power_inv {f : Dq → A} (hf : Powers f) (a : Dq) : f a * f (-a) = 1 := by
  rw [← hf.add,add_neg_cancel,hf.zero]

theorem power_ratio (L R : A →+* E) {f : Dq → A} (hf : Powers f) :
    Powers (fun a => L (f a) * R (f (-a))) := by
  constructor
  · rw [neg_zero,hf.zero,map_one,map_one,mul_one]
  · intro a b
    rw [neg_add,hf.add,hf.add,map_mul,map_mul]
    ring

theorem dip_delta (L R : A →+* E) {f : Dq → A} (hf : Powers f) (a : Dq) :
    dip L R f a = (L (f a) - R (f a)) * R (f (-a)) := by
  rw [dip,sub_mul,← map_mul,power_inv hf,map_one]

theorem dip_mixed (L R : A →+* E) {f g : Dq → A} (hf : Powers f) (hg : Powers g)
    (a b : Dq) :
    dip L R f a - dip L R g b =
      (L (f a * g (-b)) - R (f a * g (-b))) * (R (f (-a)) * L (g b)) := by
  rw [dip,dip,map_mul,map_mul]
  have e₁ : L (g b) * L (g (-b)) = 1 := by rw [← map_mul,power_inv hg,map_one]
  have e₂ : R (f a) * R (f (-a)) = 1 := by rw [← map_mul,power_inv hf,map_one]
  linear_combination -(L (f a)*R (f (-a)))*e₁ + (L (g b)*R (g (-b)))*e₂

structure IntegralAxis {S : Type} [CommRing S] (f : Dq → S) : Prop where
  law : Powers f
  divides : ∀ a, f 1 - 1 ∣ f a - 1

open Topology Filter

noncomputable def hor (a : Dq) : Gq := Multiplicative.ofAdd (a,0)
noncomputable def ver (a : Dq) : Gq := Multiplicative.ofAdd (0,a)

theorem hor_add (a b : Dq) : hor (a+b) = hor a * hor b := by
  change Multiplicative.ofAdd (a+b,0) = Multiplicative.ofAdd ((a,0)+(b,0) : Dq × Dq)
  simp
theorem ver_add (a b : Dq) : ver (a+b) = ver a * ver b := by
  change Multiplicative.ofAdd (0,a+b) = Multiplicative.ofAdd ((0,a)+(0,b) : Dq × Dq)
  simp

theorem tdisc : TotallyDisconnectedSpace Gq := by
  change TotallyDisconnectedSpace (Dq × Dq)
  infer_instance

theorem contractD (a : Dq) :
    Tendsto (fun n : ℕ => (p^n : ℕ) • a) atTop (𝓝 0) := by
  have h : ‖(p:Dq)‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hh := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const a
  simpa only [zero_mul,nsmul_eq_mul,Nat.cast_pow] using hh

theorem contractG (g : Gq) :
    Tendsto (fun n : ℕ => g^(p^n)) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (g^(p^n)).toAdd) atTop (𝓝 (0 : Dq × Dq))
  simp only [toAdd_pow]
  exact (contractD g.toAdd.1).prodMk_nhds (contractD g.toAdd.2)

theorem pro_prime (U : OpenNormalSubgroup Gq) : IsPGroup p (Gq ⧸ U.toSubgroup) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n,hn⟩ := ((contractG g).eventually (U.toOpenSubgroup.isOpen.mem_nhds
    (show 1 ∈ U.toOpenSubgroup from U.one_mem))).exists
  refine ⟨n,?_⟩
  change (QuotientGroup.mk' U.toSubgroup g)^(p^n) = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hn

theorem hor_nat (m : ℕ) : hor (m : Dq) = hor 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,pow_zero]; rfl
  | succ m ih => rw [Nat.cast_succ,hor_add,ih,pow_succ]
theorem ver_nat (m : ℕ) : ver (m : Dq) = ver 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,pow_zero]; rfl
  | succ m ih => rw [Nat.cast_succ,ver_add,ih,pow_succ]

noncomputable def ge : Gq →* Sq where
  toFun := groupElement Dq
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

theorem ge_hor : Powers (fun a : Dq => ge (hor a)) :=
  ⟨ge.map_one,fun a b => by rw [hor_add,map_mul]⟩
theorem ge_ver : Powers (fun a : Dq => ge (ver a)) :=
  ⟨ge.map_one,fun a b => by rw [ver_add,map_mul]⟩

abbrev Fib (U : ONq) := (Gq ⧸ U.toSubgroup) → Dq
abbrev Bundle := (U : ONq) → Fib U

noncomputable def coord (U : ONq) : Stage Dq U ≃ₗ[Dq] Fib U :=
  (MonoidAlgebra.coeffLinearEquiv Dq).trans (Finsupp.linearEquivFunOnFinite Dq Dq _)

noncomputable def pack (w : Sq) : Bundle (p := p) := fun U => coord U (w.val U)

theorem continuous_coord_map {U V : ONq} (L : Stage Dq U →ₗ[Dq] Stage Dq V) :
    Continuous (fun w : Dq × Bundle (p := p) => coord V (L ((coord U).symm (w.2 U)))) :=
  ((coord V).toLinearMap.comp (L.comp (coord U).symm.toLinearMap)).continuous_on_pi.comp
    ((continuous_apply U).comp continuous_snd)

theorem continuous_ge {path : Dq → Gq} (hc : Continuous path) (U : ONq) :
    Continuous (fun w : Dq × Bundle (p := p) => coord U ((ge (path w.1)).val U)) := by
  have h : Continuous (fun a : Gq ⧸ U.toSubgroup => coord U (MonoidAlgebra.of Dq _ a)) :=
    continuous_of_discreteTopology
  exact h.comp (QuotientGroup.continuous_mk.comp (hc.comp continuous_fst))

theorem closed_range_mult {path : Dq → Gq} (hc : Continuous path) (b : Sq) :
    IsClosed {a | b ∣ ge (path a)-1} := by
  let P : Set (Dq × Bundle (p := p)) := {w | ∀ (U V : ONq) (h : U ≤ V),
    coord V (transition Dq h ((coord U).symm (w.2 U))) = w.2 V}
  let Q : Set (Dq × Bundle (p := p)) := {w | ∀ U : ONq,
    coord U (b.val U * (coord U).symm (w.2 U)) =
      coord U ((ge (path w.1)).val U) - coord U 1}
  have hp : IsClosed P := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun h =>
      isClosed_eq (continuous_coord_map (transition Dq h).toLinearMap)
        ((continuous_apply V).comp continuous_snd)
  have hq : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq
      (continuous_coord_map (LinearMap.mulLeft Dq (b.val U)))
      ((continuous_ge hc U).sub continuous_const)
  have he : {a | b ∣ ge (path a)-1} = Prod.fst '' (P ∩ Q) := by
    ext a
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨(a,pack z),⟨?_,?_⟩,rfl⟩
      · intro U V h
        change coord V (transition Dq h ((coord U).symm (coord U (z.val U)))) =
          coord V (z.val V)
        rw [LinearEquiv.symm_apply_apply,z.property U V h]
      · intro U
        have e := congrArg (fun t : Sq => t.val U) hz
        change (ge (path a)).val U - 1 = b.val U * z.val U at e
        change coord U (b.val U * (coord U).symm (coord U (z.val U))) =
          coord U ((ge (path a)).val U) - coord U 1
        rw [LinearEquiv.symm_apply_apply,← e,map_sub]
    · rintro ⟨⟨a,u⟩,⟨hp',hq'⟩,rfl⟩
      have hu : ∀ (U V : ONq) (h : U ≤ V), transition Dq h ((coord U).symm (u U)) =
          (coord V).symm (u V) := by
        intro U V h
        apply (coord V).injective
        rw [LinearEquiv.apply_symm_apply]
        exact hp' U V h
      refine ⟨(⟨(fun U => (coord U).symm (u U)),hu⟩ : Sq),?_⟩
      apply Subtype.ext
      funext U
      change (ge (path a)).val U - 1 = b.val U * (coord U).symm (u U)
      apply (coord U).injective
      rw [map_sub]
      exact (hq' U).symm
  rw [he]
  exact ((hp.inter hq).isCompact.image continuous_fst).isClosed

theorem integral_axis {path : Dq → Gq} (hc : Continuous path) (h : Powers (fun a => ge (path a))) :
    IntegralAxis (fun a => ge (path a)) := by
  refine ⟨h,fun a => ?_⟩
  have hr : DenseRange (Nat.cast : ℕ → Dq) := PadicInt.denseRange_natCast
  refine hr.induction_on (p := fun a => ge (path 1)-1 ∣ ge (path a)-1)
    a (closed_range_mult hc _) (fun n => ?_)
  have he : ge (path n) = ge (path 1) ^ n := power_nat h n
  rw [he]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (ge (path 1)) 1 n

theorem int_hor : IntegralAxis (fun a : Dq => ge (hor a)) :=
  integral_axis (continuous_id.prodMk continuous_const) ge_hor

theorem int_ver : IntegralAxis (fun a : Dq => ge (ver a)) :=
  integral_axis (continuous_const.prodMk continuous_id) ge_ver

end PrimeGrid

namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
open PadicBalance (Usual)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
local notation "ONq" => OpenNormalSubgroup Gq

noncomputable def cutJet {S : Type} [CommRing S] [Algebra Dq S]
    (x : S) (n : ℕ) (c : ℕ → Dq) : S :=
  ∑ i ∈ Finset.range n, c i • x^i

theorem jet_nat {S : Type} [CommRing S] [Algebra Dq S] (s : S) (n m : ℕ) :
    (s-1)^n ∣ s^m - cutJet (s-1) n (fun i => (m.choose i : Dq)) := by
  let x := s-1
  let f : ℕ → S := fun i => (m.choose i : S) * x^i
  have h : s^m = ∑ i ∈ Finset.range (m+1), f i := by
    conv_lhs => rw [show s = x+1 by exact (sub_add_cancel s 1).symm, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow,mul_one,mul_comm]
  have u : cutJet x n (fun i => (m.choose i : Dq)) = ∑ i ∈ Finset.range n, f i := by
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

noncomputable def atStage (U : ONq) : Sq →ₐ[Dq] Stage Dq U where
  toFun z := z.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem jet_coord (U : ONq) (x : Sq) (n : ℕ) (c : ℕ → Dq) :
    coord U ((cutJet x n c).val U) =
      ∑ i ∈ Finset.range n, c i • coord U ((x^i).val U) := by
  change coord U (atStage U (cutJet x n c)) =
    ∑ i ∈ Finset.range n, c i • coord U (atStage U (x^i))
  simp only [cutJet,map_sum,map_smul]

abbrev JetSpace := (Dq × Bundle (p := p)) × (ℕ → Dq)

theorem jet_cont (U : ONq) (x : Sq) (n : ℕ) :
    Continuous (fun w : JetSpace (p := p) => coord U ((cutJet x n w.2).val U)) := by
  simp only [jet_coord]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul continuous_const


set_option maxHeartbeats 560000 in
theorem jet_closed {path : Dq → Gq} (hc : Continuous path) (x : Sq) (n : ℕ) :
    IsClosed {a | ∃ c : ℕ → Dq, x^n ∣ ge (path a)-cutJet x n c} := by
  let P : Set (JetSpace (p := p)) := {w | ∀ (U V : ONq) (h : U ≤ V),
    coord V (transition Dq h ((coord U).symm (w.1.2 U))) = w.1.2 V}
  let Q : Set (JetSpace (p := p)) := {w | ∀ U : ONq,
    coord U ((x^n).val U * (coord U).symm (w.1.2 U)) =
      coord U ((ge (path w.1.1)).val U) - coord U ((cutJet x n w.2).val U)}
  have hp : IsClosed P := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun h =>
      isClosed_eq ((continuous_coord_map (transition Dq h).toLinearMap).comp continuous_fst)
        (((continuous_apply V).comp continuous_snd).comp continuous_fst)
  have hq : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq
      ((continuous_coord_map (LinearMap.mulLeft Dq ((x^n).val U))).comp continuous_fst)
      (((continuous_ge hc U).comp continuous_fst).sub (jet_cont U x n))
  have he : {a | ∃ c : ℕ → Dq, x^n ∣ ge (path a)-cutJet x n c} =
      (fun w : JetSpace (p := p) => w.1.1) '' (P ∩ Q) := by
    ext a
    constructor
    · rintro ⟨c,z,hz⟩
      refine ⟨((a,pack z),c),⟨?_,?_⟩,rfl⟩
      · intro U V h
        change coord V (transition Dq h ((coord U).symm (coord U (z.val U)))) =
          coord V (z.val V)
        rw [LinearEquiv.symm_apply_apply,z.property U V h]
      · intro U
        have e := congrArg (fun t : Sq => t.val U) hz
        change (ge (path a)).val U - (cutJet x n c).val U = (x^n).val U * z.val U at e
        change coord U ((x^n).val U * (coord U).symm (coord U (z.val U))) =
          coord U ((ge (path a)).val U) - coord U ((cutJet x n c).val U)
        rw [LinearEquiv.symm_apply_apply,← e,map_sub]
    · rintro ⟨⟨⟨a,u⟩,c⟩,⟨hp',hq'⟩,rfl⟩
      have hu : ∀ (U V : ONq) (h : U ≤ V), transition Dq h ((coord U).symm (u U)) =
          (coord V).symm (u V) := by
        intro U V h
        apply (coord V).injective
        rw [LinearEquiv.apply_symm_apply]
        exact hp' U V h
      refine ⟨c,(⟨(fun U => (coord U).symm (u U)),hu⟩ : Sq),?_⟩
      apply Subtype.ext
      funext U
      change (ge (path a)).val U - (cutJet x n c).val U = (x^n).val U * (coord U).symm (u U)
      apply (coord U).injective
      rw [map_sub]
      exact (hq' U).symm
  rw [he]
  exact ((hp.inter hq).isCompact.image (continuous_fst.comp continuous_fst)).isClosed

def JetAxis {S : Type} [CommRing S] [Algebra Dq S] (f : Dq → S) : Prop :=
  ∀ (a : Dq) (n : ℕ), ∃ (c : ℕ → Dq) (u : S), f a-cutJet (f 1-1) n c = (f 1-1)^n*u

theorem has_jet {path : Dq → Gq} (hc : Continuous path) (h : Powers (fun a => ge (path a))) :
    JetAxis (fun a => ge (path a)) := by
  intro a n
  have hr : DenseRange (Nat.cast : ℕ → Dq) := PadicInt.denseRange_natCast
  refine hr.induction_on (p := fun t => ∃ c, (ge (path 1)-1)^n ∣ ge (path t) - cutJet (ge (path 1)-1) n c)
    a (jet_closed hc _ _) (fun m => ?_)
  have he : ge (path m) = ge (path 1)^m := power_nat h m
  rw [he]
  exact ⟨_,jet_nat _ _ _⟩

theorem jets_hor : JetAxis (fun a : Dq => ge (hor a)) :=
  has_jet (continuous_id.prodMk continuous_const) ge_hor
theorem jets_ver : JetAxis (fun a : Dq => ge (ver a)) :=
  has_jet (continuous_const.prodMk continuous_id) ge_ver

variable {S E : Type} [CommRing S] [Algebra (PadicInt p) S] [CommRing E]

noncomputable def lf (S : Type) [CommRing S] [Algebra Dq S] : S →+* S ⊗[Dq] S :=
  (Algebra.TensorProduct.includeLeft : S →ₐ[Dq] S ⊗[Dq] S).toRingHom
noncomputable def rt (S : Type) [CommRing S] [Algebra Dq S] : S →+* S ⊗[Dq] S :=
  (Algebra.TensorProduct.includeRight : S →ₐ[Dq] S ⊗[Dq] S).toRingHom

theorem tensor_map_exists (L R : S →+* E)
    (h : ∀ d : Dq, L (algebraMap Dq S d) = R (algebraMap Dq S d)) :
    ∃ F : S ⊗[Dq] S →+* E, F.comp (lf S) = L ∧ F.comp (rt S) = R := by
  let := (L.comp (algebraMap Dq S)).toAlgebra
  let l : S →ₐ[Dq] E := { L with commutes' := fun d => rfl }
  let r : S →ₐ[Dq] E := { R with commutes' := fun d => (h d).symm }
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

noncomputable def bar (f : Dq → S) (a : Dq) (u : S) : S ⊗[Dq] S :=
  (lf S u - rt S u) * rt S (f (-a))

theorem jet_agreement (x : S) (n : ℕ) (c : ℕ → Dq) (F : S ⊗[Dq] S →+* E)
    (h : F (lf S x) = F (rt S x)) :
    F (lf S (cutJet x n c)) = F (rt S (cutJet x n c)) := by
  have hs : ∀ z : Dq, lf (p := p) S (algebraMap Dq S z) = rt (p := p) S (algebraMap Dq S z) := by
    intro z
    exact ((Algebra.TensorProduct.includeLeft : S →ₐ[Dq] S ⊗[Dq] S).commutes z).trans
      ((Algebra.TensorProduct.includeRight : S →ₐ[Dq] S ⊗[Dq] S).commutes z).symm
  simp only [cutJet,Algebra.smul_def,map_sum,map_mul,map_pow,hs,h]

theorem eval_jet {f : Dq → S} (hf : Powers f) {a : Dq} {u : S}
    {n : ℕ} {c : ℕ → Dq}
    (hd : f a - cutJet (f 1-1) n c = (f 1-1)^n*u) (F : S ⊗[Dq] S →+* E)
    (h : F (lf S (f 1)) = F (rt S (f 1))) :
    F (lf S (f 1-1))^n * F (bar f a u) = dip (F.comp (lf S)) (F.comp (rt S)) f a := by
  rw [dip_delta _ _ hf,bar,map_mul F,map_sub F]
  have hx : F (lf S (f 1-1)) = F (rt S (f 1-1)) := by
    simp only [map_sub,map_one,h]
  have hj := jet_agreement _ n c F hx
  have e : F (lf S (f 1-1))^n * (F (lf S u) - F (rt S u)) =
      F (lf S (f a)) - F (rt S (f a)) := by
    have hfa := sub_eq_iff_eq_add.mp hd
    rw [hfa]
    simp only [map_add,map_mul,map_pow,hx,hj]
    ring
  rw [← mul_assoc,e]
  rfl

end PrimeGrid
