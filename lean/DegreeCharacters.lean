module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
Integer characters separating nonconstant elements of a finitely
generated field. Extend a transcendental element to a basis and
compose the field norm with total degree on its rational function field.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open MvPolynomial IntermediateField
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem degree_character (s : Set F) (hi : AlgebraicIndependent k (Subtype.val : s → F)) :
    ∃ d : adjoin k s → ℤ, (∀ x y, x ≠ 0 → y ≠ 0 → d (x*y) = d x + d y) ∧
      ∀ x : s, d ⟨x.val,subset_adjoin k s x.property⟩ = 1 := by
  let f := aeval (R := k) (Subtype.val : s → F)
  have hf : Function.Injective f := hi
  choose r t ht using fun x : adjoin k s => (mem_adjoin_iff k x.val).mp x.property
  let d := fun x : adjoin k s => ((r x).totalDegree : ℤ) - (t x).totalDegree
  have hn (x : adjoin k s) (hx : x ≠ 0) : f (r x) ≠ 0 ∧ f (t x) ≠ 0 := by
    have h : f (r x) / f (t x) ≠ 0 := (ht x).symm ▸
      (show x.val ≠ 0 from fun e => hx (Subtype.ext e))
    exact ⟨fun he => h (by rw [he,zero_div]),fun he => h (by rw [he,div_zero])⟩
  have rule (x : adjoin k s) (a b : MvPolynomial s k) (ha : f a ≠ 0) (hb : f b ≠ 0)
      (he : x.val = f a / f b) : d x = (a.totalDegree : ℤ) - b.totalDegree := by
    have h : x ≠ 0 := fun h => (div_ne_zero ha hb) (he.symm.trans (congrArg Subtype.val h))
    obtain ⟨hr,ht'⟩ := hn x h
    have hp : r x * b = a * t x := by
      apply hf
      rw [map_mul,map_mul]
      exact (div_eq_div_iff ht' hb).mp ((ht x).symm.trans he)
    have hd := congrArg totalDegree hp
    rw [totalDegree_mul_of_isDomain ((map_ne_zero_iff f hf).mp hr) ((map_ne_zero_iff f hf).mp hb),
      totalDegree_mul_of_isDomain ((map_ne_zero_iff f hf).mp ha) ((map_ne_zero_iff f hf).mp ht')] at hd
    dsimp only [d]
    omega

  refine ⟨d,?_,?_⟩
  · intro x y hx hy
    obtain ⟨hx₁,hx₂⟩ := hn x hx
    obtain ⟨hy₁,hy₂⟩ := hn y hy
    have he : (x*y).val = f (r x * r y) / f (t x * t y) := by
      rw [map_mul,map_mul,← div_mul_div_comm]
      exact congrArg₂ (· * ·) (ht x) (ht y)
    rw [rule _ _ _ (by rw [map_mul]; exact mul_ne_zero hx₁ hy₁)
      (by rw [map_mul]; exact mul_ne_zero hx₂ hy₂) he,
      totalDegree_mul_of_isDomain ((map_ne_zero_iff f hf).mp hx₁)
        ((map_ne_zero_iff f hf).mp hy₁),
      totalDegree_mul_of_isDomain ((map_ne_zero_iff f hf).mp hx₂)
        ((map_ne_zero_iff f hf).mp hy₂)]
    dsimp only [d]
    omega
  intro x
  have he : x.val = f (X x) / f 1 := by simp [f]
  rw [rule _ (X x) 1 ((map_ne_zero_iff f hf).mpr (X_ne_zero _)) (by simp) he]
  simp

theorem norm_character (E : Type) [Field E] [Algebra E F] [Module.Finite E F]
    (d : E → ℤ) (hd : ∀ x y, x ≠ 0 → y ≠ 0 → d (x*y) = d x + d y)
    (x : Additive Fˣ) (a : E) (ha : algebraMap E F a = x.toMul.val) (he : d a = 1) :
    ∃ w : Additive Fˣ →ₗ[ℤ] ℤ, w x ≠ 0 := by
  have hd1 : d 1 = 0 := by
    have h := hd _ _ one_ne_zero one_ne_zero
    rw [mul_one] at h
    omega
  let w : Additive Fˣ →+ ℤ :=
    { toFun := fun y => d (Algebra.norm E y.toMul.val)
      map_zero' := by change d (Algebra.norm E (1:F)) = 0; rw [map_one,hd1]
      map_add' := fun y z => by
        change d (Algebra.norm E (y.toMul.val * z.toMul.val)) = _
        rw [map_mul,hd _ _ (Algebra.norm_ne_zero_iff.mpr y.toMul.ne_zero)
          (Algebra.norm_ne_zero_iff.mpr z.toMul.ne_zero)] }
  have ha' : a ≠ 0 := by
    intro h
    exact x.toMul.ne_zero (by rw [← ha,h,map_zero])
  have pow (n : ℕ) : d (a^n) = n := by
    induction n with
    | zero => rw [pow_zero,hd1,Nat.cast_zero]
    | succ n ih =>
      rw [pow_succ,hd _ _ (pow_ne_zero n ha') ha',ih,he,Nat.cast_succ]
  refine ⟨w.toIntLinearMap,?_⟩
  change d (Algebra.norm E x.toMul.val) ≠ 0
  rw [← ha,Algebra.norm_algebraMap,pow]
  exact_mod_cast (Module.finrank_pos (R := E) (M := F)).ne'

theorem separate (k : Type) [Field k] [Algebra k F] [Algebra.EssFiniteType k F]
    (x : Additive Fˣ) (hx : Transcendental k x.toMul.val) :
    ∃ w : Additive Fˣ →ₗ[ℤ] ℤ, w x ≠ 0 := by
  let a := x.toMul.val
  have ht : AlgebraicIndepOn k id ({a} : Set F) :=
    (algebraicIndependent_singleton_iff (⟨a,rfl⟩ : ({a} : Set F))).mpr hx
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset ht
  let E := adjoin k s
  let _ : Algebra.IsAlgebraic E F := by
    have eq : Set.range (Subtype.val : s → F) = s := by ext; simp
    have hw := hb.isAlgebraic_field
    rw [eq] at hw
    exact hw
  let _ := Algebra.EssFiniteType.of_comp k E F
  let _ : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨d,hd,hX⟩ := degree_character s hb.1
  exact norm_character E d hd x _ rfl (hX ⟨a,hs rfl⟩)

end CurveDescent
end
