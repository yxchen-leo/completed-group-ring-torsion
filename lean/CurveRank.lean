module

public import SeparatingDerivations
public import DescendingFields
public import PrimeFlatness

/-!
The ambient vector space of logarithmic forms recovers one extra
transcendental direction over a sufficiently deep field. A finite
cardinality argument returns to the original generating family.
-/

@[expose] public section

noncomputable section
namespace CurveDescent

variable (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι]
variable {F K : Type} [Field F] [Field K] [CharP F p] [CharP K p]
  [Algebra (ZMod p) F] [Algebra (ZMod p) K] (f : F →+* K)

theorem recover
    (core : ∀ x : K, (∀ m : ℕ, ∃ y, y ^ (p^m) = x) → IsAlgebraic (ZMod p) x)
    (x : F) (hx : Transcendental (ZMod p) (f x))
    (v : ι → NilDer p (fixedField p f) F → F)
    (hv : LinearIndependent (fixedField p f) v)
    (hy : ∀ m : ℕ, ∀ i, ∃ y : F, y ∈ tier p f m ∧ form p (fixedField p f) y = v i) :
    ∃ z : Option ι → F, AlgebraicIndependent (ZMod p) z := by
  obtain ⟨c,hc,hn⟩ := first_drop p f core x hx
  obtain ⟨m,hm,he⟩ := stable_forms p f v hv c
  obtain ⟨a,ha,hnp⟩ := lost_direction p f x hc hn hm
  let E := tier p f m
  let _ := (ZMod.castHom (dvd_refl p) E).toAlgebra
  obtain ⟨D,hD⟩ := coordinate p (ZMod p) a hnp
  choose y hmem hform using hy m
  let w : ι → E := fun i => ⟨y i,hmem i⟩
  have hw : LinearIndependent E (fun i => form p (fixedField p f) (w i).val) := by
    simpa only [w,hform] using he
  have hi := independent_with_loss p (fixedField p f) E a ha D.val hD w hw
  let j : E →ₐ[ZMod p] F :=
    { E.subtype with
      commutes' := DFunLike.congr_fun
          (RingHom.ext_zmod (E.subtype.comp (algebraMap (ZMod p) E)) (algebraMap (ZMod p) F)) }
  exact ⟨_,hi.map' (f := j) j.injective⟩

open DiagonalRegular
variable {J L k : Type} [Fintype J] [Fintype L] [Field k] [Algebra k F]

omit [Fintype J] [Fintype L] in
theorem project_independent (x : J → F) (s : L → J) (hs : Function.Surjective s)
    (hi : AlgebraicIndependent k (x ∘ s)) : AlgebraicIndependent k x := by
  obtain ⟨t,ht⟩ := hs.hasRightInverse
  have hh := hi.comp t ht.injective
  simpa only [Function.comp_assoc,ht.comp_eq_id,Function.comp_id] using hh

theorem almost_of_large_family (x : J → F) (s : L → J)
    (hi : AlgebraicIndependent k (x ∘ s)) (hs : Fintype.card J ≤ Fintype.card L + 1) :
    Almost k x := by
  classical
  by_cases hf : Function.Surjective s
  · exact Or.inl (project_independent x s hf hi)
  unfold Function.Surjective at hf
  push Not at hf
  obtain ⟨j,hj⟩ := hf
  let t : L → {i // i ≠ j} := fun i => ⟨s i,hj i⟩
  have ht : Function.Injective t := fun a b e => hi.injective
    (congrArg x (congrArg Subtype.val e))
  have he : Fintype.card L = Fintype.card {i // i ≠ j} := by
    refine le_antisymm (Fintype.card_le_of_injective t ht) ?_
    rw [Fintype.card_subtype_compl (fun i => i = j)]
    simp
    omega
  refine Or.inr ⟨j,project_independent _ t
    ((Fintype.bijective_iff_injective_and_card t).mpr ⟨ht,he⟩).2 hi⟩

theorem almost_of_size (x : J → F) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (z : L → F) (hz : AlgebraicIndependent k z) (hs : Fintype.card J ≤ Fintype.card L + 1) :
    Almost k x := by
  classical
  let _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,hx,Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t,ht,hbt⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  let _ := ((Set.finite_range x).subset ht).fintype
  choose s he using fun i : t => ht i.property
  have hi : AlgebraicIndependent k (x ∘ s) := by
    rw [show x ∘ s = (Subtype.val : t → F) from funext he]
    exact hbt.1
  have hc := hz.cardinalMk_le_trdeg.trans_eq hbt.cardinalMk_eq_trdeg.symm
  have hn : Fintype.card L ≤ Fintype.card t := by simpa using hc
  exact almost_of_large_family _ s hi (by omega)

end CurveDescent
end
