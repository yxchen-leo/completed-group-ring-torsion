module

public import CharacterPairs
public import PairRegularity

/-!
The regular sequence and diagonal statements at every thickness for
any two independent lattice directions. Both hold integrally and over
every quotient by a power of p.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra MvPowerSeries Support RingTheory.Sequence

variable {B : Type} [CommRing B] {f h : MvPowerSeries Bool B}
local notation "S" => MvPowerSeries Bool B
local notation "E" => Both Bool B
local notation "l" => first B Bool
local notation "r" => second B Bool

/-- The two conditions actually used by the thickened calculation. -/
structure SupportPair (f h : S) : Prop where
  regular : ∀ n : ℕ, IsWeaklyRegular S [f^n,h^n]
  equal : ∀ (n : ℕ) (φ : S), r φ - l φ ∈ Ideal.span {(l f)^n,(l h)^n}

namespace SupportPair
variable (H : SupportPair f h)
include H

theorem pair_flat [IsNoetherianRing B] (n : ℕ) :
    IsWeaklyRegular E [(l f)^n,(l h)^n] := by
  let := flat_both B Bool
  have ht := (H.regular n).of_flat («S» := Both Bool B)
  simp only [List.map_cons,List.map_nil,map_pow] at ht
  exact ht

theorem diagonal_mem (n : ℕ) (u : E) :
    u - l (mu u) ∈ Ideal.span {(l f)^n,(l h)^n} := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hu hv
  | tmul a b =>
    have he : TensorProduct.tmul (MvPolynomial Bool B) a b = l a * r b := by
      change _ = TensorProduct.tmul (MvPolynomial Bool B) a (1:S) *
        TensorProduct.tmul (MvPolynomial Bool B) (1:S) b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he,map_mul,mu_left,mu_right,map_mul,← mul_sub]
    exact Ideal.mul_mem_left _ _ (H.equal _ _)

theorem contraction (n : ℕ) (u : E) :
    u ∈ Ideal.span {(l f)^n,(l h)^n} ↔ mu u ∈ Ideal.span {f^n,h^n} := by
  constructor
  · rintro hu
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hu
    rw [map_add,map_mul,map_mul,map_pow,map_pow,mu_left,mu_left]
    exact Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩
  intro hu
  have he := left_mem hu
  rw [map_pow,map_pow] at he
  simpa using (Ideal.span {(l f)^n,(l h)^n}).add_mem (H.diagonal_mem n u) he

end SupportPair

theorem map_pair {R T : Type} [CommRing R] [CommRing T] (ρ : R →+* T)
    {a b z : R} (hz : z ∈ Ideal.span {a,b}) :
    ρ z ∈ Ideal.span {ρ a,ρ b} := by
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hz
  rw [map_add,map_mul,map_mul]
  exact Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩

theorem from_box (hv : constantCoeff h = 0)
    (hm : ∀ n : ℕ, ∀ i : Bool, ∃ m : ℕ, (X i : S)^m ∈ Ideal.span {f^n,h^n})
    [IsNoetherianRing B] : SupportPair f h := by
  constructor
  · intro n
    obtain ⟨s,hs⟩ := hm n false
    obtain ⟨t,ht⟩ := hm n true
    by_cases hn : n = 0
    · simp only [hn,pow_zero]
      simp
    refine regular_of_middle (middle_coordinates hs ht) (cc_jacobson ?_)
    rw [map_pow,hv,zero_pow hn]
  intro n φ
  obtain ⟨s,hs⟩ := hm n false
  obtain ⟨t,ht⟩ := hm n true
  have hl : boxE (B := B) s t ≤ Ideal.span {(l f)^n,(l h)^n} := by
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl|hm)
    · have h' := left_mem hs
      simp only [map_pow] at h'
      exact h'
    rw [Set.mem_singleton_iff] at hm
    rw [hm]
    have h' := left_mem ht
    simp only [map_pow] at h'
    exact h'
  exact hl (difference _ _ _)

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra MvPowerSeries Support
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "P" => (PadicInt p × PadicInt p)

theorem axis_in_residue {f h : A} {i : Bool} (hi : Common f h i) :
    ∃ m : ℕ, X i ^ m ∈ Ideal.span {residue p f,residue p h} := by
  obtain ⟨z,hz,_,m,he⟩ := hi
  exact ⟨m,he ▸ map_pair (residue p) hz⟩

theorem p_jacobson : (p : A) ∈ (⊥ : Ideal A).jacobson := by
  apply IsLocalRing.maximalIdeal_le_jacobson
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,map_natCast,
    PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
  exact fun h => hp.out.coprime_iff_not_dvd.mp h (dvd_refl _)

/-- Integral comparison is allowed for every independent pair, without
a primitivity or determinant-unit condition. -/
theorem character_pair {x y : P} (hne : area x y ≠ 0) :
    SupportPair (direction x) (direction y) := by
  constructor
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨s,hs⟩ := axis_in_residue (common_axis hne n false)
    obtain ⟨t,ht⟩ := axis_in_residue (common_axis hne n true)
    exact regular_of_middle (middle_lift _ (residue_onto p) (residue_kernel p)
      (scalar_regular D Bool p hp.out.ne_zero) p_jacobson (middle_coordinates hs ht))
        (cc_jacobson (by rw [map_pow,direction,map_sub,unit_const,map_one,sub_self,zero_pow hn]))
  intro n φ
  simpa only [map_pow] using common_difference (common_axis hne n false)
    (common_axis hne n true) φ

variable {B : Type} [CommRing B] (ρ : PadicInt p →+* B)
local notation "q" => MvPowerSeries.map ρ (σ := Bool)

theorem common_mod {f h : A} {i : Bool} (hi : Common f h i)
    (hn : IsNilpotent (p : B)) :
    ∃ s : ℕ, X i ^ s ∈ Ideal.span {q f,q h} := by
  obtain ⟨z,hz,_,m,he⟩ := hi
  have hs : (X i)^m - z ∈ RingHom.ker (residue p) := by
    rw [RingHom.mem_ker,map_sub,map_pow,residue_X,he,sub_self]
  rw [residue_kernel,Ideal.mem_span_singleton] at hs
  obtain ⟨a,ha⟩ := hs
  let J := Ideal.span {q f,q h}
  have ha' := congrArg (q) ha
  rw [map_sub,map_pow,map_X,map_mul,map_natCast] at ha'
  have hi : (X i)^m - q z ∈ J.radical := by
    obtain ⟨d,hd⟩ := hn
    rw [ha']
    refine ⟨d,?_⟩
    have hp' : (p : MvPowerSeries Bool B)^d = 0 := by
      rw [← map_natCast (C : B →+* MvPowerSeries Bool B) p,← map_pow,hd,map_zero]
    rw [mul_pow,hp',zero_mul]
    exact J.zero_mem
  have ht := J.radical.add_mem hi (Ideal.le_radical (map_pair (q) hz))
  rw [sub_add_cancel] at ht
  obtain ⟨s,hs⟩ := ht
  exact ⟨m*s,by rwa [pow_mul]⟩

theorem reduced_pair [IsNoetherianRing B] {x y : P}
    (hne : area x y ≠ 0) (hn : IsNilpotent (p : B)) :
    SupportPair (q (direction x)) (q (direction y)) := by
  apply from_box
  · rw [constantCoeff_map,direction,map_sub,unit_const,map_one,sub_self,map_zero]
  intro n i
  rw [← map_pow,← map_pow]
  exact common_mod ρ (common_axis hne n i) hn


theorem prime_power_pair {x y : P} (hne : area x y ≠ 0) (a : ℕ) :
    SupportPair (MvPowerSeries.map (PadicInt.toZModPow a) (direction x))
      (MvPowerSeries.map (PadicInt.toZModPow a) (direction y)) := by
  refine reduced_pair _ hne ⟨a,?_⟩
  rw [← Nat.cast_pow,ZMod.natCast_self]

end PlaneDiagonal
end
