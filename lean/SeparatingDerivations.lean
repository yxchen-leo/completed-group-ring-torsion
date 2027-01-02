module

public import DifferentialTest
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Algebra.Polynomial.Derivation

/-!
A non-pth-power has a p-nilpotent coordinate derivation sending it
to one. A maximal field omitting the element gives a simple purely
inseparable presentation. The ordinary polynomial derivative descends.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open IntermediateField Polynomial Module
variable (p : ℕ) [hp : Fact p.Prime]
variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharP F p]

theorem maximal_avoiding [CharP k p] [PerfectRing k p] (x : F) (hx : ¬ ∃ y, y ^ p = x) :
    ∃ E : IntermediateField k F, x ∉ E ∧ (∀ z : F, z ^ p ∈ E) ∧
      ∀ y : F, y ∉ E → x ∈ (E⟮y⟯ : IntermediateField E F) := by
  classical
  let T : IntermediateField k F := (frobenius F p).fieldRange.toIntermediateField (fun a => by
    refine RingHom.mem_fieldRange.mpr ⟨algebraMap k F ((frobeniusEquiv k p).symm a),?_⟩
    rw [frobenius_def,← map_pow]
    exact congrArg (algebraMap k F) ((frobeniusEquiv k p).apply_symm_apply a))
  have ht : x ∉ T := fun h => hx (RingHom.mem_fieldRange.mp h)
  let s := {E : IntermediateField k F | x ∉ E}
  have H : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ U ∈ s, ∀ z ∈ c, z ≤ U := by
    intro c hc hch y hy
    let _ : Nonempty c := ⟨⟨y,hy⟩⟩
    refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
    change x ∉ ((↑(⨆ i : c, i.val)) : Set F)
    rw [coe_iSup_of_directed hch.directedOn.directed_val,Set.mem_iUnion]
    exact fun ⟨i,hi⟩ => hc i.property hi
  obtain ⟨E,hle,hm⟩ := zorn_le_nonempty₀ s H T ht
  refine ⟨E,hm.1,fun z => hle (RingHom.mem_fieldRange.mpr ⟨z,rfl⟩),?_⟩
  intro y hy
  by_contra h
  have hl : E ≤ (E⟮y⟯ : IntermediateField E F).restrictScalars k :=
    fun a ha => algebraMap_mem _ (⟨a,ha⟩ : E)
  exact hy (hm.2 h hl (mem_adjoin_simple_self E y))

theorem simple_power (E : IntermediateField k F) (x : F) (hx : x ∉ E) (ht : x ^ p ∈ E) :
    IsIntegral E x ∧ minpoly E x = X ^ p - C (⟨x ^ p,ht⟩ : E) := by
  let a : E := ⟨x^p,ht⟩
  have hr : aeval x (X^p - C a) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hm := monic_X_pow_sub_C a hp.out.ne_zero
  refine ⟨⟨_,hm,hr⟩,(minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime hp.out ?_) hr hm).symm⟩
  intro y he
  have hy : (y : F) ^ p = x ^ p := congrArg Subtype.val he
  exact hx ((frobenius_inj F p hy) ▸ y.property)

theorem generated_by (E : IntermediateField k F) (x : F) (hx : x ∉ E)
    (ht : ∀ y : F, y ^ p ∈ E)
    (he : ∀ y : F, y ∉ E → x ∈ (E⟮y⟯ : IntermediateField E F)) :
    Function.Surjective (aeval (R := E) x) := by
  have hs (y : F) (hy : y ∉ E) : finrank E E⟮y⟯ = p := by
    obtain ⟨hi,hm⟩ := simple_power p E y hy (ht y)
    rw [adjoin.finrank hi,hm,natDegree_X_pow_sub_C]
  intro y
  have h : y ∈ E⟮x⟯ := by
    by_cases hy : y ∈ E
    · exact IntermediateField.algebraMap_mem E⟮x⟯ (⟨_,hy⟩ : E)
    let _ := adjoin.finiteDimensional (simple_power p E y hy (ht y)).1
    rw [eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr (he y hy))
      ((hs x hx).trans (hs y hy).symm)]
    exact mem_adjoin_simple_self E y
  change y ∈ (E⟮x⟯).toSubalgebra at h
  rw [adjoin_toSubalgebra_of_isAlgebraic,Algebra.adjoin_singleton_eq_range_aeval] at h
  · exact h
  intro z hz
  rw [show z = x from hz]
  exact (simple_power p E x hx (ht x)).1.isAlgebraic

theorem coordinate (k : Type) [Field k] [Algebra k F] [CharP k p] [PerfectRing k p]
    (x : F) (hx : ¬ ∃ y, y ^ p = x) :
    ∃ d : NilDer p k F, d.val x = 1 := by
  obtain ⟨E,hxE,ht,he⟩ := maximal_avoiding p (k := k) x hx
  let _ : CharP E p := CharP.of_ringHom_of_ne_zero (algebraMap k E) p hp.out.ne_zero
  let _ : CharP E[X] p := CharP.of_ringHom_of_ne_zero C p hp.out.ne_zero
  have hs := generated_by p E x hxE ht he
  have hd (P : E[X]) (hP : aeval x P = 0) : aeval x (derivative' P) = 0 := by
    have hm : derivative (minpoly E x) = 0 := by
      rw [(simple_power p E x hxE (ht x)).2,map_sub,derivative_X_pow,derivative_C,
        CharP.cast_eq_zero,map_zero,zero_mul,sub_zero]
    obtain ⟨Q,rfl⟩ := minpoly.dvd E x hP
    rw [derivative'_apply,derivative_mul,hm,zero_mul,zero_add,map_mul,minpoly.aeval,zero_mul]
  let d := Derivation.liftOfSurjective (d := derivative') hs hd
  have hn : Function.Semiconj (aeval (R := E) x) derivative d := by
    intro P
    exact (Derivation.liftOfSurjective_apply (d := derivative') hs hd P).symm
  refine ⟨⟨d.restrictScalars k,?_⟩,?_⟩
  · intro t
    obtain ⟨P,rfl⟩ := hs t
    change (d : F → F)^[p] (aeval x P) = 0
    have hf : (p.factorial : E[X]) = 0 := (CharP.cast_eq_zero_iff E[X] p _).mpr
      (Nat.dvd_factorial hp.out.pos le_rfl)
    rw [← hn.iterate_right p P,iterate_derivative_eq_factorial_smul_sum,
      nsmul_eq_mul,hf,zero_mul,map_zero]
  change d x = 1
  simpa using (hn X).symm

end CurveDescent
end
