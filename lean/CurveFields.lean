module

public import LocalSteps
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Perfect

/-!
Laurent-series constants, descent, and the dimension inequality in the
formal-curve argument of Section 3. The hypotheses on the source spaces and
maps in dimension are the remaining differential-geometric input.
-/

@[expose] public section
noncomputable section
namespace CurveFields
open HahnSeries
variable (p : ℕ) [hp : Fact p.Prime]
variable {k : Type} [Field k] [CharP k p]
local notation "K" => HahnSeries ℤ k

local instance laurentChar : CharP K p := CharP.of_ringHom_of_ne_zero C p hp.out.ne_zero

def powers (k : Type) [Field k] [CharP k p] (m : ℕ) : Subfield (HahnSeries ℤ k) :=
  (iterateFrobenius (HahnSeries ℤ k) p m).fieldRange

theorem mem (x : K) (m : ℕ) : x ∈ powers p k m ↔ ∃ y : K, y ^ (p^m) = x := by
  simp only [powers,RingHom.mem_fieldRange,iterateFrobenius_def]

theorem order_eq (x : K) (h : ∀ m : ℕ, x ∈ powers p k m) : x.order = 0 := by
  have d (m : ℕ) : p ^ m ∣ x.order.natAbs := by
    obtain ⟨y,hy⟩ := (mem p x m).mp (h m)
    rw [← hy,order_pow,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact Int.natAbs_eq_zero.mp <| Nat.eq_zero_of_dvd_of_lt (d _) (Nat.lt_pow_self hp.out.one_lt)

theorem decreasing : Antitone (powers p k) := by
  intro a b hab x hx
  obtain ⟨y,hy⟩ := (mem p x b).mp hx
  refine (mem p x a).mpr ⟨y ^ p^(b-a),?_⟩
  rw [← pow_mul,← pow_add,Nat.sub_add_cancel hab,hy]

variable [PerfectRing k p]

theorem constant_mem (c : k) (m : ℕ) : C c ∈ powers p k m := by
  obtain ⟨y,hy⟩ := (bijective_iterateFrobenius k p m).surjective c
  rw [iterateFrobenius_def] at hy
  exact (mem p _ m).mpr ⟨C y,by rw [← map_pow,hy]⟩

theorem intersection (x : K) : (∀ m : ℕ, x ∈ powers p k m) ↔ ∃ c : k, x = C c := by
  constructor
  · intro hx
    refine ⟨x.coeff 0,sub_eq_zero.mp ?_⟩
    have hm (m : ℕ) := (powers p k m).sub_mem (hx m) (constant_mem p (x.coeff 0) m)
    apply coeff_order_eq_zero.mp
    rw [order_eq p _ hm]
    simp
  rintro ⟨c,rfl⟩
  exact constant_mem p c

variable (F : Subfield (HahnSeries ℤ k))
def stage (m : ℕ) : Subfield F := (powers p k (m + 1)).comap F.subtype
def constants (F : Subfield (HahnSeries ℤ k)) : Subfield F := (C : k →+* K).fieldRange.comap F.subtype

omit [PerfectRing k p] in
theorem antitone : Antitone (stage p F) := by
  intro a b hab x hx
  exact decreasing p (Nat.succ_le_succ hab) hx

theorem common (x : F) : (∀ m, x ∈ stage p F m) ↔ x ∈ constants F := by
  change (∀ m, x.val ∈ powers p k (m+1)) ↔ x.val ∈ (C : k →+* K).fieldRange
  rw [RingHom.mem_fieldRange]
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := (intersection p x.val).mp (fun m => decreasing p m.le_succ (hx m))
    exact ⟨c,hc.symm⟩
  rintro ⟨c,hc⟩ m
  rw [← hc]
  exact constant_mem p c _

omit [PerfectRing k p] in
theorem proper_power (h : F) (hh : h.val ∉ powers p k 1) (m : ℕ) :
    h ^ (p^(m+1)) ∈ stage p F m ∧ ¬ ∃ y : F, y ∈ stage p F m ∧ y^p = h^(p^(m+1)) := by
  have hem : (h^(p^(m+1)) : F).val = h.val ^ (p^(m+1)) :=
    map_pow F.subtype h _
  constructor
  · exact (mem p _ _).mpr ⟨_,hem.symm⟩
  rintro ⟨y,hy,e⟩
  obtain ⟨z,hz⟩ := (mem p y.val (m+1)).mp hy
  apply hh
  apply (mem p _ 1).mpr
  refine ⟨z,?_⟩
  apply iterateFrobenius_inj K p (m+1)
  rw [iterateFrobenius_def,iterateFrobenius_def,pow_one,← pow_mul,mul_comm,pow_mul,hz]
  exact (map_pow F.subtype y p).symm.trans ((congrArg F.subtype e).trans hem)

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V]

theorem independent_at (v : ι → V) (h : LinearIndependent (constants F) v) :
    ∃ m : ℕ, LinearIndependent (stage p F m) v := by
  have hc (x : ι → F) (h₁ : Fintype.linearCombination F v x = 0)
      (h₂ : ∀ i m, x i ∈ stage p F m) : x = 0 := by
    let c : ι → constants F := fun i => ⟨x i,(common p F _).mp (h₂ i)⟩
    have e : ∑ i, c i • v i = 0 := h₁
    funext i
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp h c e i)
  obtain ⟨m,hm⟩ := LocalSteps.descend _ _ (antitone p F) hc
  refine ⟨m,Fintype.linearIndependent_iff.mpr ?_⟩
  intro x hx i
  have hz := hm (fun j => (x j).val) hx (fun j => (x j).property)
  exact Subtype.ext (congrFun hz i)

open Module

theorem dimension (v : ι → V) (h : LinearIndependent (constants F) v) (d : ℕ)
    (W : ℕ → Type) [∀ m, AddCommGroup (W m)] [∀ m, Module (stage p F m) (W m)]
    [∀ m, Module.Finite (stage p F m) (W m)]
    (f : ∀ m, W m →ₗ[stage p F m] V)
    (hd : ∀ m, finrank (stage p F m) (W m) = d)
    (hr : ∀ m i, v i ∈ (f m).range)
    (hk : ∀ m, ∃ z : W m, z ≠ 0 ∧ f m z = 0) :
    Fintype.card ι + 1 ≤ d := by
  obtain ⟨m,hm⟩ := independent_at p F v h
  have hi : LinearIndependent (stage p F m) (fun i => (⟨v i,hr m i⟩ : (f m).range)) :=
    LinearIndependent.of_comp (f m).range.subtype hm
  have hl := hi.fintype_card_le_finrank
  have ht := (f m).finrank_range_add_finrank_ker
  obtain ⟨z,hz,hz'⟩ := hk m
  have ht' : 0 < finrank (stage p F m) (f m).ker := by
    apply finrank_pos_iff.mpr
    exact ⟨⟨⟨z,hz'⟩,0,fun he => hz (congrArg Subtype.val he)⟩⟩
  rw [hd] at ht
  omega

end CurveFields
end
