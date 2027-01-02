module

public import AdaptedFrames
public import FullSupport

/-!
Integral word lifts for normalized group relations. Their coordinates
are the integer coordinates of the word modulo every prime containing
the relations, and exactly those coordinates on the diagonal.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open Module

variable {J G R S : Type} [CommRing R] [CommRing S] [Fintype J]
  [AddCommGroup G] (b : Basis J ℤ G) (δ : G → R)

structure Words (D : G → J → R) : Prop where
  eval : ∀ x, form (δ ∘ b) (D x) = δ x
  first : ∀ P : Ideal R, (∀ i, δ (b i) ∈ P) → ∀ x j, D x j - coords b R x j ∈ P

theorem all_relations {D : G → J → R} {x : G}
    (he : form (δ ∘ b) (D x) = δ x)
    (P : Ideal R) (h : ∀ i, δ (b i) ∈ P) : δ x ∈ P := by
  rw [← he,form,Fintype.linearCombination_apply]
  exact P.sum_mem fun i _ => P.mul_mem_left _ (h i)

theorem make_words (hz : δ 0 = 0)
    (ha : ∀ x y, δ (x+y) = δ x + (δ x+1) * δ y) : ∃ D, Words b δ D := by
  let H (x : G) := ∃ u, form (δ ∘ b) u = δ x ∧
    ∀ P : Ideal R, (∀ i, δ (b i) ∈ P) → ∀ j, u j - coords b R x j ∈ P
  have hex (x : G) : H x := by
    have hx : x ∈ AddSubgroup.closure (Set.range b) := by
      rw [← Submodule.span_int_eq_addSubgroupClosure,b.span_eq]
      trivial
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      refine ⟨Pi.basisFun R J j,DiagonalRegular.form_basis _ j,?_⟩
      intro P h i
      rw [coords,Basis.constr_basis,sub_self]
      exact P.zero_mem
    | zero =>
      refine ⟨0,by simp [hz],?_⟩
      simp
    | add y z _ _ hy hz' =>
      obtain ⟨u,hu,hu'⟩ := hy
      obtain ⟨v,hv,hv'⟩ := hz'
      refine ⟨u + (δ y + 1) • v,by rw [map_add,map_smul,hu,hv,ha,smul_eq_mul],?_⟩
      intro P h i
      have hy' := all_relations b δ (D:=fun _ => u) hu P h
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add]
      convert P.add_mem (P.add_mem (hu' P h i) (hv' P h i)) (P.mul_mem_right (v i) hy') using 1
      ring
    | neg y _ hy =>
      obtain ⟨u,hu,hu'⟩ := hy
      have hi := ha (-y) y
      rw [neg_add_cancel,hz] at hi
      have he : form (δ ∘ b) (-((δ (-y)+1) • u)) = δ (-y) := by
        rw [map_neg,map_smul,hu,smul_eq_mul]
        exact (neg_eq_iff_add_eq_zero.mpr (by rw [add_comm];exact hi.symm))
      refine ⟨_,he,?_⟩
      intro P h i
      have hy' := all_relations b δ (D:=fun _ => -((δ (-y)+1) • u)) he P h
      simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,map_neg]
      convert P.neg_mem (P.add_mem (hu' P h i) (P.mul_mem_right (u i) hy')) using 1
      ring
  unfold H at hex
  choose D h₁ h₂ using hex
  exact ⟨D,h₁,fun P h x => h₂ x P h⟩

theorem Words.map {b : Basis J ℤ G} {δ : G → R} {D : G → J → R}
    (h : Words b δ D) (f : R →+* S) {δ' : G → S} (he : ∀ x, f (δ x) = δ' x) :
    Words b δ' ((vectors f).map ∘ D) where
  eval x := by
    rw [show δ' ∘ b = f ∘ (δ ∘ b) from funext fun i => (he _).symm,
      Function.comp_apply,form_vectors,h.eval,he]
  first P hp x j := by
    have hh : f (D x j - coords b R x j) ∈ P :=
      h.first (Ideal.comap f P) (fun i => show f _ ∈ P by rw [he];exact hp i) x j
    simpa only [map_sub,coords_apply,map_intCast,Function.comp_apply,vectors_apply] using hh

theorem Words.diagonal {b : Basis J ℤ G} {δ : G → R} {D : G → J → R}
    (h : Words b δ D) (f : R →+* S) (he : ∀ x, f (δ x) = 0) (x : G) :
    (vectors f).map (D x) = coords b S x := by
  have hh := (h.map f (δ':=0) he).first ⊥ (by simp) x
  exact funext fun j => sub_eq_zero.mp (Ideal.mem_bot.mp (hh j))

open DiagonalRegular Algebra.TensorProduct
open scoped TensorProduct

variable (B : Type) [CommRing B] [Algebra B S] (χ : Multiplicative G →* S)

def diff (x : G) := ratio B χ (Multiplicative.ofAdd x)

theorem words : ∃ D, Words b (diff B χ) D := by
  apply make_words
  · simp [diff,ratio,Algebra.TensorProduct.one_def]
  intro x y
  have he : diff B χ (x+y) + 1 = (diff B χ x + 1) * (diff B χ y + 1) := by
    simp only [diff,ratio,sub_add_cancel,tmul_mul_tmul]
    rw [← map_mul χ,← map_mul χ,← mul_inv]
    rfl
  linear_combination he

end SeriesLocal
end
