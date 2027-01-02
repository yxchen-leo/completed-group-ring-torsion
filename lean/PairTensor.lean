module

public import ZerothBalance
public import PairElimination

/-!
The coefficient quotient after eliminating a pair has the universal
property of the tensor over the polynomial ring in its two parameters.
The isomorphism preserves every pure tensor.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open RingBalance SeriesLocal DiagonalRegular MvPowerSeries
open scoped TensorProduct
variable {B G I : Type} [CommRing B] [Group G] (χ : G →* MvPowerSeries Bool B)
    (b : Bool ⊕ I → G)
local notation "A" => MvPowerSeries Bool B
local notation "P" => (MvPolynomial Bool B)
local notation "T" => Full B
local notation "L" => lft B A
local notation "R" => rgt B A
local notation "v" => (b ∘ Sum.inl)
local notation "a" => ratio B χ ∘ b
local notation "J" => Axes.balanced (a)

theorem ratio_balance : J = zeroIdeal χ v := by
  rw [zeroIdeal,form,Fintype.range_linearCombination,Axes.balanced]
  congr 1
  ext t
  constructor
  · rintro (rfl|ht)
    · exact ⟨false,rfl⟩
    exact ⟨true,(Set.mem_singleton_iff.mp ht).symm⟩
  rintro ⟨i,rfl⟩
  cases i
  · exact Or.inl rfl
  exact Or.inr (Set.mem_singleton _)

def pairSubst : P →+* A :=
  (MvPolynomial.aeval («R»:=B) (fun i => χ (b (.inl i)) - 1)).toRingHom

theorem pair_agree {S : Type} [CommRing S] (l r : A →+* S) :
    Agree l r (Set.range (C : B →+* A) ∪ Set.range (χ ∘ v)) ↔
      Agree l r (Set.range (pairSubst χ b)) := by
  have hC (c : B) : pairSubst χ b (MvPolynomial.C c) = C c := MvPolynomial.aeval_C _ _
  have hX (i : Bool) : pairSubst χ b (MvPolynomial.X i) = χ (b (.inl i)) - 1 :=
    MvPolynomial.aeval_X _ _
  constructor
  · intro h
    have he : l.comp (pairSubst χ b) = r.comp (pairSubst χ b) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply,hC]
        exact h _ (Or.inl (Set.mem_range_self c))
      intro i
      simp only [RingHom.comp_apply,hX,
        map_sub,map_one]
      exact congrArg (· - 1) (h _ (Or.inr (Set.mem_range_self i)))
    rintro _ ⟨r,rfl⟩
    exact DFunLike.congr_fun he r
  intro h z hz
  apply h
  rcases hz with ⟨c,rfl⟩|⟨i,rfl⟩
  · exact ⟨MvPolynomial.C c,MvPolynomial.aeval_C _ _⟩
  refine ⟨MvPolynomial.X i + 1,?_⟩
  simp only [map_add,hX,map_one,
    sub_add_cancel,Function.comp_apply]

theorem two_polynomials :
    Presents («A»:=A) (E:=T ⧸ J)
      ((Ideal.Quotient.mk (J)).comp (L)) ((Ideal.Quotient.mk (J)).comp (R))
      (Set.range (pairSubst χ b)) := by
  have ht := transfer_ideal (J) (ratio_balance χ b) _
    («l»:=L) («r»:=R) (zero_presents χ v)
  exact ht.change ((pair_agree χ b _ _).mp ht.same) fun l r => (pair_agree χ b l r).mpr

/-- Both factor maps are fixed. The polynomial algebra acts by the
two chosen series with no unit determinant requirement. -/
theorem pair_tensor :
    let _ := (pairSubst χ b).toAlgebra
    ∃ e : (T ⧸ J) ≃+* (A ⊗[P] A), ∀ u w : A,
      e (Ideal.Quotient.mk _ (u ⊗ₜ[B] w)) = u ⊗ₜ[P] w := by
  let _ := (pairSubst χ b).toAlgebra
  obtain ⟨e,hl,hr⟩ := (two_polynomials χ b).equiv (canonical P A)
  refine ⟨e,fun u w => ?_⟩
  rw [pure,map_mul,map_mul]
  exact (congrArg₂ (· * ·) (hl u) (hr w)).trans (pure P A u w).symm

end PlaneDiagonal
end
