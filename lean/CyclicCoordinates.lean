module

public import PadicPlane
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# The closed graph of a dense cyclic generator

The two projections on the closed graph of the integer powers are bijective
in the infinite case. This gives coordinates preserving the chosen generator.
-/

@[expose] public section

namespace CyclicAmbient
open Topology Multiplicative AllOrders
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
local notation "D" => ℤ_[p]
local notation "Z" => Multiplicative D

def graphSub (p : ℕ) [Fact p.Prime] (g : G) : Subgroup (G × Multiplicative ℤ_[p]) :=
  (Subgroup.zpowers (g,ofAdd (1 : ℤ_[p]))).topologicalClosure

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem graph_int (g : G) (k : ℤ) :
    (g^k,ofAdd (k : D)) ∈ graphSub p g := by
  apply Subgroup.le_topologicalClosure
  exact Subgroup.mem_zpowers_iff.mpr ⟨k,Prod.ext rfl (toAdd.injective
    ((toAdd_zpow _ k).trans (by simp [zsmul_eq_mul])))⟩

theorem zero_second (g x : G)
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (hx : (x,(1 : Z)) ∈ graphSub p g) : x = 1 := by
  by_contra h
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x)) (Set.mem_compl_singleton_iff.mpr (Ne.symm h))
  let q := QuotientGroup.mk' U.toSubgroup
  obtain ⟨n,hn⟩ := hpro U (q g)
  have hne : q x ≠ 1 := fun ht =>
    (Set.mem_compl_singleton_iff.mp (hu ((QuotientGroup.eq_one_iff x).mp ht))) rfl
  have ha : IsOpen {z : G | q z ≠ 1} := by
    have hh : {z : G | q z ≠ 1} = (U : Set G)ᶜ :=
      Set.ext fun z => not_congr (QuotientGroup.eq_one_iff (N := U.toSubgroup) z)
    exact hh.symm ▸ U.toOpenSubgroup.isClosed.isOpen_compl
  obtain ⟨y,⟨hy,hy'⟩,hyz⟩ := (mem_closure_iff.mp hx) _
    (ha.prod (show IsOpen {w : Z | w.toAdd ∈ vecIdeal n} from open_vec n))
    ⟨hne, (vecIdeal n).zero_mem⟩
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hyz
  change (ofAdd (1 : D) ^ k).toAdd ∈ vecIdeal n at hy'
  rw [toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,mul_one] at hy'
  obtain ⟨l,hl⟩ := PadicInt.norm_int_le_pow_iff_dvd.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (k : D) n).mpr hy')
  apply hy
  change q (g ^ k) = 1
  rw [map_zpow,hl,← Int.natCast_pow,zpow_mul,zpow_natCast,hn,one_zpow]

theorem zero_first (g : G) (y : D)
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (hg : ¬ IsOfFinOrder g) (hy : ((1 : G),ofAdd y) ∈ graphSub p g) : y = 0 := by
  by_contra h
  have hc : IsClosed (graphSub p g : Set (G × Z)) :=
    Subgroup.isClosed_topologicalClosure _
  have ha (z : D) : ((1 : G),ofAdd (z * y)) ∈ graphSub p g := by
    refine isClosed_property (p := fun t : D => ((1 : G),ofAdd (t*y)) ∈ graphSub p g)
      PadicInt.denseRange_intCast (hc.preimage
       (continuous_const.prodMk (continuous_id.mul continuous_const : Continuous (fun t : D => t*y)))) ?_ z
    intro k
    rw [← zsmul_eq_mul,ofAdd_zsmul]
    have ha' : ((1 : G),ofAdd y)^k = ((1 : G),ofAdd y ^ k) := Prod.ext (one_zpow _) rfl
    exact ha' ▸ (graphSub p g).zpow_mem hy k
  have hb : ((1 : G),ofAdd ((p : D)^y.valuation)) ∈ graphSub p g := by
    have he : (↑(PadicInt.unitCoeff h)⁻¹ : D) * y = (p : D)^y.valuation := by
      exact (congrArg ((↑(PadicInt.unitCoeff h)⁻¹ : D) * ·) (PadicInt.unitCoeff_spec h)).trans
        (Units.inv_mul_cancel_left _ _)
    exact he ▸ ha (↑(PadicInt.unitCoeff h)⁻¹)
  have hi := (graphSub p g).div_mem (graph_int g (↑(p^y.valuation : ℕ))) hb
  apply hg
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p^y.valuation,pow_pos hp.out.pos _,zero_second g _ hpro ?_⟩
  rw [zpow_natCast] at hi
  simpa using hi

/-- The graph closure gives coordinates taking the dense generator to 1. -/
theorem coordinates (g : G)
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (hd : Dense (Subgroup.zpowers g : Set G)) (hg : ¬ IsOfFinOrder g) :
    ∃ f : G ≃* Z, Continuous f ∧ Continuous f.symm ∧ f g = ofAdd 1 := by
  let K := graphSub p g
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  let a := (MonoidHom.fst G Z).domRestrict K
  let b := (MonoidHom.snd G Z).domRestrict K
  have ca : Continuous a := continuous_fst.comp continuous_subtype_val
  have cb : Continuous b := continuous_snd.comp continuous_subtype_val
  have ia : Function.Injective a := by
    refine (injective_iff_map_eq_one a).mpr ?_
    rintro ⟨⟨x,y⟩,h⟩ (hx : x = 1)
    subst x
    exact Subtype.ext (Prod.ext rfl (toAdd.injective (zero_first g y.toAdd hpro hg h)))
  have ib : Function.Injective b := by
    refine (injective_iff_map_eq_one b).mpr ?_
    rintro ⟨⟨x,y⟩,h⟩ (hy : y = 1)
    subst y
    exact Subtype.ext (Prod.ext (zero_second g x hpro h) rfl)
  have sa : Function.Surjective a := by
    intro x
    refine closure_minimal (t := Set.range a) ?_ (isCompact_range ca).isClosed (hd x)
    intro y hy
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨⟨_,graph_int (p := p) g k⟩,rfl⟩
  have sb : Function.Surjective b := by
    intro y
    have hc : IsClosed (Set.range b) := (isCompact_range cb).isClosed
    refine closure_minimal (s := Set.range (Int.cast : ℤ → D))
      (t := (Set.range b : Set Z)) ?_ hc (PadicInt.denseRange_intCast y.toAdd)
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨_,graph_int (p := p) g k⟩,rfl⟩
  let e := MulEquiv.ofBijective a ⟨ia,sa⟩
  let f := MulEquiv.ofBijective b ⟨ib,sb⟩
  have ca' : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) ca).symm.continuous
  have cb' : Continuous f.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := f.toEquiv) cb).symm.continuous
  refine ⟨e.symm.trans f, cb.comp ca', ca.comp cb',?_⟩
  let z : K := ⟨(g,ofAdd 1), Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
  exact congrArg f (e.symm_apply_apply z)

end
end CyclicAmbient
