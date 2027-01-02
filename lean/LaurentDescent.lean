module

public import CurveFields
public import Mathlib.RingTheory.Algebraic.Basic

/-!
Perfect core of finite extensions of the Laurent field.
Independence of a finite list of powers descends to a single
Frobenius level. Taking roots then contradicts a uniform degree bound.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open Module
variable (p : ℕ) [hp : Fact p.Prime]
variable {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K]

omit [CharP K p] in
theorem free_powers (x : K) (hx : Transcendental (ZMod p) x) (n : ℕ) :
    LinearIndependent (ZMod p) (fun i : Fin n => x ^ (i:ℕ)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c h i => ?_
  open Polynomial in
    have hz : ∑ j : Fin n, c j • (X ^ (j:ℕ) : (ZMod p)[X]) = 0 := by
      apply (transcendental_iff_injective.mp hx)
      simpa only [map_sum,map_smul,map_pow,aeval_X,map_zero] using h
    simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Fin.val_inj] using
      congrArg (fun f => Polynomial.coeff f (i:ℕ)) hz

local notation "L" => HahnSeries ℤ (ZMod p)
local instance laurentChar : CharP L p :=
  CharP.of_ringHom_of_ne_zero HahnSeries.C p hp.out.ne_zero

variable [Algebra (HahnSeries ℤ (ZMod p)) K]

omit [CharP K p] in
theorem independent_laurent (x : K) (hx : Transcendental (ZMod p) x) (n : ℕ) :
    ∃ m : ℕ, LinearIndependent (CurveFields.powers p (ZMod p) m)
      (fun i : Fin n => x ^ (i:ℕ)) := by
  let v := fun i : Fin n => x ^ (i:ℕ)
  have hc (c : Fin n → L) (h₁ : Fintype.linearCombination L v c = 0)
      (h₂ : ∀ i m, c i ∈ CurveFields.powers p (ZMod p) m) : c = 0 := by
    choose a ha using fun i => (CurveFields.intersection p (c i)).mp (h₂ i)
    have he : (algebraMap L K).comp HahnSeries.C = algebraMap (ZMod p) K :=
      RingHom.ext_zmod _ _
    have hz : ∑ i, a i • v i = 0 := by
      change ∑ i, c i • v i = 0 at h₁
      simp only [ha,Algebra.smul_def,← RingHom.comp_apply,he] at h₁
      simpa only [Algebra.smul_def] using h₁
    funext i
    rw [ha,Fintype.linearIndependent_iff.mp (free_powers p x hx n) a hz i,map_zero]
    rfl
  obtain ⟨m,hm⟩ := LocalSteps.descend _ _ (CurveFields.decreasing p (k := ZMod p)) hc
  refine ⟨m,Fintype.linearIndependent_iff.mpr ?_⟩
  intro x hx i
  have hz := hm (fun j => (x j).val) hx (fun j => (x j).property)
  exact Subtype.ext (congrFun hz i)

/-- The intersection of all Frobenius images in a finite extension of
the Laurent field is algebraic over the prime field. -/
theorem core (d : ℕ)
    (hd : ∀ y : K, ¬ LinearIndependent L (fun i : Fin (d+1) => y ^ (i:ℕ)))
    (x : K) (hx : ∀ m : ℕ, ∃ y, y ^ (p^m) = x) : IsAlgebraic (ZMod p) x := by
  by_contra ht
  obtain ⟨m,hm⟩ := independent_laurent p x ht (d+1)
  obtain ⟨y,hy⟩ := hx m
  apply hd y
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  let t := fun j => (⟨c j ^ (p^m),(CurveFields.mem p _ _).mpr ⟨c j,rfl⟩⟩ :
    CurveFields.powers p (ZMod p) m)
  have he : ∑ j, t j • (x ^ (j:ℕ)) = 0 := by
    change ∑ j, (c j ^ (p^m)) • (x ^ (j:ℕ)) = 0
    have h := congrArg (iterateFrobenius K p m) hc
    simp only [map_sum,Algebra.smul_def,map_mul,map_pow,map_zero] at h
    simp only [Algebra.smul_def,map_pow,← hy]
    simpa only [iterateFrobenius_def] using h
  have hi : c i ^ (p^m) = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.mp hm t he i)
  exact eq_zero_of_pow_eq_zero hi

end CurveDescent
end
