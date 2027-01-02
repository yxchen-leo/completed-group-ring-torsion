module

public import SeriesFlat
public import RingPresentations
public import RegularRatios

/-!
Eliminating the relation for 1+x gives the algebraic tensor product
over the one-variable polynomial ring. The quotient preserves the two
series maps and all remaining normalized relations.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open PlaneAlgebra RingBalance MvPowerSeries DiagonalRegular
open scoped TensorProduct
variable (B : Type) [CommRing B] {R G : Type} [CommRing R] [Group G]
local notation "S" => MvPowerSeries Unit B
local notation "E" => Both Unit B
local notation "P" => MvPolynomial Unit B
local notation "L" => lft B (MvPowerSeries Unit B)
local notation "R₁" => rgt B (MvPowerSeries Unit B)
local notation "l" => first B Unit
local notation "r" => second B Unit
local notation "X₁" => (X () : MvPowerSeries Unit B)

theorem variable_balance (u v : S →+* R) (h : Agree u v (Set.range (C : B →+* S) ∪ {1+X₁})) :
    Agree u v (Set.range (algebraMap P S)) := by
  let c := algebraMap P S
  have hc (a : B) : u (C a) = v (C a) := h _ (Or.inl (Set.mem_range_self a))
  have hx : u X₁ = v X₁ := by
    have he := h _ (Or.inr (Set.mem_singleton (1+X₁)))
    rwa [map_add,map_add,map_one,map_one,add_right_inj] at he
  have he : u.comp c = v.comp c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (congrArg u (MvPolynomial.coe_C a)).trans
        ((hc a).trans (congrArg v (MvPolynomial.coe_C a).symm))
    rintro ⟨⟩
    exact (congrArg u (MvPolynomial.coe_X (R:=B) ())).trans
      (hx.trans (congrArg v (MvPolynomial.coe_X (R:=B) ()).symm))
  exact fun _ ⟨p,hp⟩ => hp ▸ DFunLike.congr_fun he p

theorem raw_projection :
    ∃ q : (S ⊗[B] S) →+* E, Function.Surjective q ∧
      (∀ u, q (L u) = l u) ∧ (∀ u, q (R₁ u) = r u) ∧
      ∀ u, q u = 0 → u ∈ RingBalance.rel L R₁ {1+X₁} := by
  have h := (canonical B S).add {1+X₁}
  have hm : Agree l r (Set.range (C : B →+* S) ∪ {1+X₁}) := by
    rintro _ (⟨b,rfl⟩ | h)
    · exact on_scalar B Unit b
    rw [Set.mem_singleton_iff.mp h,map_add,map_add,map_one,map_one,on_variable]
  have ht := (canonical P S).change hm (fun a b => variable_balance B a b)
  obtain ⟨e,hl,hr⟩ := h.equiv ht
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk _),e.surjective.comp Ideal.Quotient.mk_surjective,
    hl,hr,fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hx.trans (map_zero e).symm))⟩

variable (χ : G →* MvPowerSeries Unit B)
def relation (g : G) := l (χ g) * r (χ g⁻¹) - 1

theorem single_projection {u : G} (hu : χ u = 1+X₁) :
    ∃ q : (S ⊗[B] S) →+* E, Function.Surjective q ∧
      (∀ t, q (L t) = l t) ∧ (∀ t, q (R₁ t) = r t) ∧
      (∀ v, q (ratio B χ v) = relation B χ v) ∧
      RingHom.ker q = Ideal.span {ratio B χ u} := by
  obtain ⟨q,hq,hl,hr,hk⟩ := raw_projection B
  have he (v : G) : q (ratio B χ v) = relation B χ v := by
    rw [ratio,pure,relation,map_sub,map_mul,hl,hr,map_one]
  refine ⟨q,hq,hl,hr,he,le_antisymm ?_ ?_⟩
  · intro z hz
    apply (show RingBalance.rel L R₁ {1+X₁} ≤ Ideal.span {ratio B χ u} from ?_) (hk z hz)
    apply Ideal.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [Set.mem_singleton_iff.mp hw,← hu]
    have ht : ratio B χ u * R₁ (χ u) = L (χ u) - R₁ (χ u) := by
      rw [ratio,pure,sub_mul,one_mul,mul_assoc,← map_mul,← map_mul,
        inv_mul_cancel,map_one,map_one,mul_one]
    dsimp only [SetLike.mem_coe]
    rw [← ht]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,he,relation]
  have hc : l (χ u) = r (χ u) := by
    rw [hu,map_add,map_add,map_one,map_one,on_variable]
  rw [hc,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,sub_self]

end CyclicKoszul
end
