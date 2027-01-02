module

public import FullImage
public import FullRegular
public import SupportPairs
public import LogarithmicJet

/-!
The full group presentation meets the regularity and
diagonal-kernel hypotheses of the supported comparison criterion.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra RingBalance MvPowerSeries SeriesLocal DiagonalRegular
open Support KoszulExterior PrincipalParts Module
variable {B : Type} [CommRing B] {f h : MvPowerSeries Bool B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

def fullMap (B : Type) [CommRing B] : Full B →ₐ[MvPowerSeries Bool B] MvPowerSeries Bool B :=
  { diag B with commutes' := fun r => diag_left r }

variable {G I : Type} [Group G] (χ : G →* MvPowerSeries Bool B)
  (b : Bool ⊕ I → G) (hb : ∀ j, χ (b (.inl j)) = 1 + X j)
local notation "a" => ratio B χ ∘ b

include hb in
theorem eliminate_two (H : SupportPair f h) (k : ℕ) (z : T)
    (hz : atLevel f h k (fullMap B z) = 0) :
    z ∈ multiples T (a (.inl false)) (a (.inl true)) ⊔ multiples T ((fl f)^k) ((fl h)^k) := by
  have hr : RingTheory.Sequence.IsWeaklyRegular S [f,h] := by simpa using H.regular 1
  obtain ⟨u,v,he⟩ := (exact_denominator hr _ _).mp hz
  have hq : project B z ∈ Ideal.span {(first B Bool f)^k,(first B Bool h)^k} :=
    (H.contraction _ _).mpr (Ideal.mem_span_pair.mpr ⟨u,v,by
      rw [mul_comm u,mul_comm v]; exact he.symm⟩)
  obtain ⟨l,r,hp⟩ := Ideal.mem_span_pair.mp hq
  obtain ⟨l,rfl⟩ := project_onto B l
  obtain ⟨r,rfl⟩ := project_onto B r
  let t := (fl f)^k*l + (fl h)^k*r
  have ht : project B (z-t) = 0 := by
    unfold t
    rw [map_sub,map_add,map_mul,map_mul,map_pow,map_pow,project_left,project_left,
      mul_comm _ (project B l),mul_comm _ (project B r),hp,sub_self]
  exact Submodule.mem_sup.mpr ⟨z-t,project_ker B χ b hb _ ht,t,⟨l,r,rfl⟩,sub_add_cancel _ _⟩

def fullJoin (R I : Type) [CommRing R] : (I → R) →ₗ[R] (Bool ⊕ I → R) where
  toFun := Axes.join
  map_add' _ _ := by funext j; cases j <;> simp [Axes.join]
  map_smul' _ _ := by funext j; cases j <;> simp [Axes.join]

theorem fullSplit (R I : Type) [CommRing R] :
    Split Axes.tail (fullJoin R I) (Axes.single I false) (Axes.single I true) :=
  ⟨rfl,rfl,rfl,fun z => ⟨_,_,Axes.split z⟩⟩

variable [Fintype I]
theorem full_diag (v : Bool ⊕ I → T) : fullMap B (form a v) = 0 := by
  change diag B (Fintype.linearCombination _ _ v) = 0
  simp only [Fintype.linearCombination_apply,Function.comp_apply,smul_eq_mul,
    map_sum,map_mul,diag_ratio,mul_zero,Finset.sum_const_zero]

include hb in
omit [Fintype I] in
theorem standard_blocks [IsNoetherianRing B] (H : SupportPair f h) (k : ℕ) :
    Blocks (a (.inl false)) (a (.inl true)) ((fl f)^k) ((fl h)^k) (project B) where
  onto := project_onto B
  zero := ⟨project_zero B χ b hb _,project_zero B χ b hb _⟩
  gap := project_ker B χ b hb
  first := project_regular B χ b hb
  second := full_parameter B H k
  after := by rw [map_pow,map_pow,project_left,project_left];exact H.pair_flat k

include hb in
theorem standard_control [IsNoetherianRing B] (H : SupportPair f h) :
    Controlled Axes.tail (fullJoin T I) (Axes.single I false) (Axes.single I true)
      (form a) f h (fullMap B) where
  split := fullSplit _ _
  zero := full_diag χ b
  regular := full_parameter B H
  pair k := by
    rw [Axes.single_form,Axes.single_form]
    exact (standard_blocks χ b hb H k).on_support
  reduce k := by
    rw [Axes.single_form,Axes.single_form]
    exact eliminate_two χ b hb H k

end PlaneDiagonal
end
