module

public import LaurentDescent

/-!
Descent through intersections with the Frobenius images of the
ambient field. The first drop is located separately for one transcendental
element, so no assumption about a generator at level one is needed.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
variable (p : ℕ) [hp : Fact p.Prime]
variable {F K : Type} [Field F] [Field K] [CharP K p] (f : F →+* K)

def tier (m : ℕ) : Subfield F := (iterateFrobenius K p m).fieldRange.comap f
def fixedField : Subfield F := ⨅ m : ℕ, tier p f m

theorem mem_tier (m : ℕ) (x : F) :
    x ∈ tier p f m ↔ ∃ y : K, y ^ (p^m) = f x := by
  simp only [tier,Subfield.mem_comap,RingHom.mem_fieldRange,iterateFrobenius_def]

theorem tier_zero (x : F) : x ∈ tier p f 0 :=
  (mem_tier p f _ _).mpr ⟨f x,by simp⟩

theorem down : Antitone (tier p f) := by
  intro i j hij x hx
  obtain ⟨y,hy⟩ := (mem_tier p f _ _).mp hx
  refine (mem_tier p f _ _).mpr ⟨y^(p^(j-i)),?_⟩
  rw [← pow_mul,← pow_add,Nat.sub_add_cancel hij,hy]

variable [CharP F p] [Algebra (ZMod p) K]

theorem perfect_core
    (core : ∀ x : K, (∀ m : ℕ, ∃ y, y ^ (p^m) = x) → IsAlgebraic (ZMod p) x) :
    PerfectRing (fixedField p f) p := by
  let C := fixedField p f
  let _ := (ZMod.castHom (dvd_refl p) C).toAlgebra
  let i := f.comp C.subtype
  let h : Algebra.IsAlgebraic (ZMod p) C := by
    refine ⟨fun x => ?_⟩
    apply (isAlgebraic_ringHom_iff_of_comp_eq (RingEquiv.refl (ZMod p)) i
      i.injective (RingHom.ext_zmod _ _)).mp
    exact core _ fun m => (mem_tier p f m _).mp (Subfield.mem_iInf.mp x.property m)
  let _ := Algebra.IsAlgebraic.perfectField (ZMod p) (L := C)
  exact PerfectField.toPerfectRing p

omit [CharP F p] in
theorem first_drop
    (core : ∀ x : K, (∀ m : ℕ, ∃ y, y ^ (p^m) = x) → IsAlgebraic (ZMod p) x)
    (x : F) (hx : Transcendental (ZMod p) (f x)) :
    ∃ c : ℕ, x ∈ tier p f c ∧ x ∉ tier p f (c+1) := by
  classical
  have h : ∃ m : ℕ, x ∉ tier p f m := by
    by_contra! he
    exact hx (core _ fun m => (mem_tier p f m x).mp (he m))
  have h₁ := Nat.find_spec h
  have h₀ : Nat.find h ≠ 0 := fun he => h₁ (he.symm ▸ tier_zero p f x)
  refine ⟨Nat.find h - 1,not_not.mp (Nat.find_min h (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

omit [CharP F p] [Algebra (ZMod p) K] in
theorem lost_direction (x : F) {c : ℕ} (hc : x ∈ tier p f c) (hn : x ∉ tier p f (c+1))
    {m : ℕ} (hm : c < m) :
    ∃ a : tier p f m, (∃ y : F, y ^ p = a.val) ∧ ¬ ∃ y : tier p f m, y ^ p = a := by
  obtain ⟨z,hz⟩ := (mem_tier p f _ _).mp hc
  let a := x^(p^(m-c))
  have he : z ^ (p^m) = f a := by
    dsimp only [a]
    rw [map_pow,← hz,← pow_mul,← pow_add,Nat.add_sub_of_le hm.le]
  refine ⟨⟨a,(mem_tier p f m _).mpr ⟨z,he⟩⟩,⟨x^(p^(m-c-1)),?_⟩,?_⟩
  · change _ = a
    rw [← pow_mul,← pow_succ,Nat.sub_add_cancel (by omega)]
  rintro ⟨y,hy⟩
  obtain ⟨u,hu⟩ := (mem_tier p f _ _).mp y.property
  apply hn
  refine (mem_tier p f _ _).mpr ⟨u,?_⟩
  apply iterateFrobenius_inj K p (m-c)
  rw [iterateFrobenius_def,iterateFrobenius_def,← pow_mul,← pow_add,
    show c+1+(m-c) = m+1 by omega,pow_succ,pow_mul,hu,← map_pow,← map_pow]
  exact congrArg f (congrArg Subtype.val hy)

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V]

omit [CharP F p] [Algebra (ZMod p) K] in
theorem stable_forms (v : ι → V) (h : LinearIndependent (fixedField p f) v) (c : ℕ) :
    ∃ m : ℕ, c < m ∧ LinearIndependent (tier p f m) v := by
  have hc (x : ι → F) (h₁ : Fintype.linearCombination F v x = 0)
      (h₂ : ∀ i m, x i ∈ tier p f m) : x = 0 := by
    let a : ι → fixedField p f := fun i => ⟨x i,Subfield.mem_iInf.mpr (h₂ i)⟩
    have e : ∑ i, a i • v i = 0 := h₁
    funext i
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp h a e i)
  obtain ⟨m,hm⟩ := LocalSteps.descend _ _ (down p f) hc
  refine ⟨m+c+1,by omega,Fintype.linearIndependent_iff.mpr ?_⟩
  intro x hx i
  have hz := hm (fun j => (x j).val) hx
    (fun j => down p f (show m ≤ m+c+1 by omega) (x j).property)
  exact Subtype.ext (congrFun hz i)

end CurveDescent
end
