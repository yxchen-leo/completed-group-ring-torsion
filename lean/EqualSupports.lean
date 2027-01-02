module

public import PuncturedChange
public import LatticeReading

/-!
Composition and the inverse maps for equal radicals. For a pair of
independent p-adic directions the axial support enlarges to the pair
integrally, and the two supports coincide after reduction.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable {x y} {f h u v : R} (U : Enlargement x y f h)

theorem row_comp (V : Enlargement f h u v) (W : Enlargement x y u v) :
    let a := K.rowMap U
    let b := K.rowMap V
    let c := K.rowMap W
    b.first.comp a.first = c.first ∧ b.localMap.comp a.localMap = c.localMap ∧
    b.last.comp a.last = c.last := by
  intro a b c
  refine ⟨LinearMap.ext ?_,LinearMap.ext ?_,LinearMap.ext ?_⟩
  · intro z
    obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 z
    rw [comp_apply,a.chart i _ (U.matrix i),b.chart _ _ (V.matrix _),
      c.chart _ _ ((U.matrix i).trans (V.matrix _)),compose_one]
  · intro z
    obtain ⟨i,w,hw⟩ := K.representative x y R z
    change K.localAt x y i (Submodule.Quotient.mk w) = z at hw
    rw [← hw,comp_apply,a.support i _ (U.matrix i),b.support _ _ (V.matrix _),
      c.support _ _ ((U.matrix i).trans (V.matrix _)),compose_enlarge]
  intro z
  obtain ⟨i,w,hw⟩ := Module.DirectLimit.exists_of z
  change K.zeroAt x y i w = z at hw
  rw [← hw,comp_apply,a.zero i _ (U.matrix i),b.zero _ _ (V.matrix _),
    c.zero _ _ ((U.matrix i).trans (V.matrix _)),compose_zero]

theorem row_refl (H : Enlargement x y x y) :
    let a := K.rowMap H
    a.first = LinearMap.id ∧ a.localMap = LinearMap.id ∧ a.last = LinearMap.id := by
  intro a
  refine ⟨LinearMap.ext ?_,LinearMap.ext ?_,LinearMap.ext ?_⟩
  · intro z
    obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 z
    rw [a.chart i i (nextPair x y i i le_rfl),next_one,id_apply]
    exact Module.DirectLimit.of_f (f:=K.pushOne x y 0) (hij:=le_rfl) (x:=Submodule.Quotient.mk w)
  · intro z
    obtain ⟨i,w,hw⟩ := K.representative x y R z
    change K.localAt x y i (Submodule.Quotient.mk w) = z at hw
    rw [← hw,a.support i i (nextPair x y i i le_rfl),id_apply]
    exact K.at_step x y i i le_rfl _
  intro z
  obtain ⟨i,w,hw⟩ := Module.DirectLimit.exists_of z
  change K.zeroAt x y i w = z at hw
  rw [← hw,a.zero i i (nextPair x y i i le_rfl),next_zero,id_apply]
  exact Module.DirectLimit.of_f (f:=K.pushZero x y) (hij:=le_rfl) (x:=w)

theorem row_left_inverse (V : Enlargement f h x y) :
    let a := K.rowMap U
    let b := K.rowMap V
    Function.LeftInverse b.first a.first ∧ Function.LeftInverse b.localMap a.localMap ∧
      Function.LeftInverse b.last a.last := by
  have W : Enlargement x y x y :=
    ⟨U.middle,Ideal.le_radical (Ideal.subset_span (Or.inl rfl)),
      Ideal.le_radical (Ideal.subset_span (Or.inr (Set.mem_singleton _)))⟩
  obtain ⟨ha,hb,hc⟩ := K.row_comp U V W
  obtain ⟨ha',hb',hc'⟩ := K.row_refl W
  exact ⟨DFunLike.congr_fun (ha.trans ha'),DFunLike.congr_fun (hb.trans hb'),
    DFunLike.congr_fun (hc.trans hc')⟩

theorem row_iso (V : Enlargement f h x y) :
    let a := K.rowMap U
    Function.Bijective a.first ∧ Function.Bijective a.localMap ∧ Function.Bijective a.last := by
  obtain ⟨l,m,n⟩ := K.row_left_inverse U V
  obtain ⟨l',m',n'⟩ := K.row_left_inverse V U
  exact ⟨⟨l.injective,l'.surjective⟩,⟨m.injective,m'.surjective⟩,⟨n.injective,n'.surjective⟩⟩

end Support.Low
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Support RingBalance
variable {B : Type} [CommRing B] [IsNoetherianRing B]
   {x y f h : MvPowerSeries Bool B}
local notation "l" => lft B (MvPowerSeries Bool B)

theorem full_enlargement (H : SupportPair x y) (U : Enlargement x y f h) :
    Enlargement (l x) (l y) (l f) (l h) := by
  have lift {z : MvPowerSeries Bool B} (hz : z ∈ (Ideal.span {x,y}).radical) :
      l z ∈ (Ideal.span {l x,l y}).radical := by
    obtain ⟨m,hm⟩ := hz
    exact ⟨m,(map_pow (l) z m) ▸ map_pair (l) hm⟩
  refine ⟨?_,lift U.first,lift U.second⟩
  intro i
  exact (regular_iff.mp (full_parameter B H i)).2

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D

theorem axial_enlargement (x y : D × D) :
    Enlargement (X false) (X true) (direction x) (direction y) := by
  have mem (u : D × D) : direction u ∈ Ideal.span {X false,X true} := by
    have h := in_pair (coordAxis p false) (coordAxis p true) u.1 u.2
    rw [← build_axes,axis_parameter,axis_parameter] at h
    exact h
  exact ⟨fun n => (regular_iff.mp (pair_origin.regular n)).2,Ideal.le_radical (mem x),
    Ideal.le_radical (mem y)⟩

theorem same_special_support {x y : D × D} (h : area x y ≠ 0) (a : ℕ) :
    let ρ := MvPowerSeries.map (σ:=Bool) (PadicInt.toZModPow (p:=p) a)
    Enlargement (X false) (X true) (ρ (direction x)) (ρ (direction y)) ∧
    Enlargement (ρ (direction x)) (ρ (direction y)) (X false) (X true) := by
  intro ρ
  have hx : SupportPair (X false) (X true : MvPowerSeries Bool (ZMod (p^a))) := by
    have hn : area (coordAxis p false) (coordAxis p true) ≠ 0 := by simp [area,coordAxis]
    have h' := prime_power_pair hn a
    rw [axis_parameter,axis_parameter,map_X,map_X] at h'
    exact h'
  have lift {z : A} (hz : z ∈ (Ideal.span {X false,X true}).radical) :
      ρ z ∈ (Ideal.span {X false,X true}).radical := by
    obtain ⟨m,hm⟩ := hz
    have hi := map_pair ρ hm
    rw [map_pow,map_X,map_X] at hi
    exact ⟨m,hi⟩
  have h₀ := axial_enlargement x y
  have H : IsNilpotent (p : ZMod (p^a)) := ⟨a,by rw [← Nat.cast_pow,ZMod.natCast_self]⟩
  have ht (i : Bool) : X i ∈ (Ideal.span {ρ (direction x),ρ (direction y)}).radical := by
    have he := common_mod (PadicInt.toZModPow a) (common_axis h 1 i) H
    rw [pow_one,pow_one] at he
    exact he
  exact ⟨⟨fun n => (regular_iff.mp (hx.regular n)).2,lift h₀.first,lift h₀.second⟩,
    ⟨fun n => (regular_iff.mp ((prime_power_pair h a).regular n)).2,ht false,ht true⟩⟩

end PlaneDiagonal
end
