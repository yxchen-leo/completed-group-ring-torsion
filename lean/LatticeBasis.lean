module

public import IntegralLines

/-!
A finite free lattice and the kernel of a map to a torsion-free
group. Lift a basis of the image, adjoin a basis of the kernel and
distinguish a member minimizing a given integer-valued weight.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem split_lattice (f : G →ₗ[ℤ] H) [Free ℤ f.range] :
    ∃ Φ : (f.range × f.ker) ≃ₗ[ℤ] G,
      (∀ z y, f (Φ (z,y)) = z.val) ∧ (∀ y, Φ (0,y) = y.val) := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have he (z) : f (g z) = z.val := congrArg Subtype.val (LinearMap.congr_fun hg z)
  let F := g.coprod f.ker.subtype
  have h (z y) : f (F (z,y)) = z.val := by
    change f (g z + y.val) = _
    rw [map_add,he,show f y.val = 0 from y.property,add_zero]
  have h₀ (y) : F (0,y) = y.val := by
    change g 0 + y.val = _
    rw [map_zero,zero_add]
  have hI : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ heq
    have hh : x = x' := Subtype.ext ((h x y).symm.trans ((congrArg f heq).trans (h x' y')))
    subst x'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel (show g x + y.val = g x + y'.val from heq)))
  have hS : Function.Surjective F := by
    intro x
    let a := f.rangeRestrict x
    have hb : x - g a ∈ f.ker := by rw [LinearMap.mem_ker,map_sub,he]; exact sub_self _
    exact ⟨(a,⟨x-g a,hb⟩),add_sub_cancel _ _⟩
  exact ⟨LinearEquiv.ofBijective F ⟨hI,hS⟩,h,h₀⟩

theorem separated_basis [Free ℤ G] [Module.Finite ℤ G] [IsTorsionFree ℤ H]
    (f : G →ₗ[ℤ] H) {x : G} (hx : x ≠ 0) (hf : f x = 0) :
    ∃ (L K : Type) (_ : Fintype L) (_ : Fintype K) (c : Basis (L ⊕ K) ℤ G),
      LinearIndependent ℤ (f ∘ c ∘ Sum.inl) ∧ Nonempty K ∧
      (∀ j, f (c (.inr j)) = 0) := by
  have : Free ℤ f.range := Module.free_of_finite_type_torsion_free'
  have : Free ℤ f.ker := Module.free_of_finite_type_torsion_free'
  have : Nontrivial f.ker := ⟨⟨⟨x,hf⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩
  obtain ⟨Φ,hΦ,h₀⟩ := split_lattice f
  let l := finBasis ℤ f.range
  let k := finBasis ℤ f.ker
  let c := (l.prod k).map Φ
  refine ⟨Fin (finrank ℤ f.range),Fin (finrank ℤ f.ker),inferInstance,inferInstance,
    c,?_,k.index_nonempty,?_⟩
  · have he : f ∘ c ∘ Sum.inl = f.range.subtype ∘ l := by
      funext i
      simp only [Function.comp_apply,c,Basis.map_apply,Basis.prod_apply,Sum.elim_inl]
      exact hΦ _ _
    rw [he]
    exact l.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
  intro i
  simp only [c,Basis.map_apply,Basis.prod_apply,Sum.elim_inr,Function.comp_apply]
  exact hΦ _ _

variable {L K : Type} [Fintype K]

theorem distinguish [Nonempty K] (f : G →ₗ[ℤ] H) (c : Basis (L ⊕ K) ℤ G)
    (h₁ : LinearIndependent ℤ (f ∘ c ∘ Sum.inl)) (h₂ : ∀ i, f (c (.inr i)) = 0)
    (a : K → ℕ) :
    ∃ (T : Type) (_ : Fintype T) (b : Basis (L ⊕ Option T) ℤ G),
      LinearIndependent ℤ (f ∘ b ∘ Sum.inl) ∧
      (∀ i, f (b (.inr i)) = 0) ∧
      ∃ j, b (.inr none) = c (.inr j) ∧
        ∀ i, ∃ l, b (.inr i) = c (.inr l) ∧ a j ≤ a l := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  let T := {i : K // i ≠ j}
  let q := Equiv.sumCongr (Equiv.refl L) (Equiv.optionSubtypeNe j)
  let b := c.reindex q.symm
  have he (x) : b x = c (q x) := c.reindex_apply _ x
  refine ⟨T,inferInstance,b,?_,?_,j,?_,?_⟩
  · rw [show b ∘ Sum.inl = c ∘ Sum.inl from funext fun i => he (.inl i)]
    exact h₁
  · exact fun i => (congrArg f (he (.inr i))).trans (h₂ _)
  · simp [he,q]
  exact fun i => ⟨_,he (.inr i),hj _ (Finset.mem_univ _)⟩

end PlaneDiagonal
end
