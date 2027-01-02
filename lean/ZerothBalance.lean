module

public import VariableChange
public import PrecisionReduction

/-!
The zeroth Koszul homology ring is the original balanced tensor.
Both embeddings of the series ring commute with this identification
and with reduction. No coordinate vectors are required in the basis.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open RingBalance MvPowerSeries SeriesLocal DiagonalRegular
open scoped TensorProduct
variable {B G I : Type} [CommRing B] [Group G] [Fintype I] (χ : G →* MvPowerSeries Bool B)
    (v : I → G)
local notation "A" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "L" => lft B A
local notation "R" => rgt B A
local notation "d" => form (ratio B χ ∘ v)

def zeroIdeal : Ideal (Full B) := (d).range

theorem zero_rel : zeroIdeal χ v = RingBalance.rel (L) (R) (Set.range (χ ∘ v)) := by
  have h (g : G) : ratio B χ g * R (χ g) = L (χ g) - R (χ g) := by
    rw [ratio,pure,sub_mul,one_mul,mul_assoc,← map_mul,← map_mul,inv_mul_cancel,map_one,
      map_one,mul_one]
  have hh (g : G) : (L (χ g) - R (χ g)) * R (χ g⁻¹) = ratio B χ g := by
    rw [← h,mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,mul_one]
  rw [zeroIdeal,form,Fintype.range_linearCombination,RingBalance.rel]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    simp only [Function.comp_apply,SetLike.mem_coe]
    rw [← hh]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_,Set.mem_range_self i,rfl⟩)
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  simp only [Function.comp_apply,SetLike.mem_coe]
  rw [← h]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))

abbrev zeroth := T ⧸ zeroIdeal χ v
def zeroL : A →+* zeroth χ v := (Ideal.Quotient.mk _).comp (L)
def zeroR : A →+* zeroth χ v := (Ideal.Quotient.mk _).comp (R)

theorem zero_presents :
    Presents («A»:=A) (E:=zeroth χ v) (zeroL χ v) (zeroR χ v) (Set.range C ∪ Set.range (χ ∘ v)) :=
  transfer_ideal _ (zero_rel χ v) _ ((canonical B A).add (Set.range (χ ∘ v)))

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module AllOrders PlaneAlgebra RingBalance MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G]
  (Γ : Subgroup (Plane p)) (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (b : Basis I ℤ G) (hc : Covers e Γ)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "χ" => letters e
local notation "J" => Set.range (C : D →+* A) ∪ Set.range (χ ∘ v)
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 600000

include hc

theorem basis_balance : Presents («A»:=A) (E:=M Γ) (ringL Γ) (ringR Γ) (J) := by
  refine (literal Γ).change ?_ ?_
  · rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
    · exact (literal Γ).same _ (scalar_in Γ a)
    exact (literal Γ).same _ (char_in Γ ((hc (.ofAdd (e (b i)))).mpr ⟨_,rfl⟩))
  intro T _ L R h
  refine agree_group Γ L R (fun a => h _ (Or.inl (Set.mem_range_self a))) ?_
  intro y hy
  obtain ⟨g,hg⟩ := (hc y).mp hy
  have h' : Multiplicative.ofAdd (e g) = y := congrArg Multiplicative.ofAdd hg
  rw [← h']
  exact agree_letters b (L.toMonoidHom.comp χ) (R.toMonoidHom.comp χ)
    (fun i => h _ (Or.inr (Set.mem_range_self i))) g

variable [Fintype I]

theorem integral_zeroth :
    ∃ f : M Γ ≃+* zeroth χ (v), (∀ x, f (ringL Γ x) = zeroL χ (v) x) ∧
      (∀ x, f (ringR Γ x) = zeroR χ (v) x) :=
  (basis_balance Γ e b hc).equiv (zero_presents χ (v))

variable (a : ℕ)
local notation "B" => ZMod (p^a)
local notation "ρ" => PadicInt.toZModPow (p:=p) a
local notation "q" => MvPowerSeries.map (σ:=Bool) (ρ)
local notation "τ" => changeLetters e (ρ)
local notation "S" => MvPowerSeries Bool (ZMod (p^a))

omit hc [Fintype I] in
theorem image_balance :
    (q) '' (J) = Set.range (C : B →+* S) ∪ Set.range (τ ∘ v) := by
  rw [Set.image_union,← Set.range_comp,← Set.range_comp]
  have he : (q) ∘ (C : D →+* A) = (C : B →+* S) ∘ (ρ) := funext fun _ => map_C _ _
  rw [he,Function.Surjective.range_comp (onto_power p a)]
  rfl

theorem finite_zeroth :
    ∃ f : ModN (M Γ) (p^a) ≃+* zeroth τ (v),
      (∀ x, f (Ideal.Quotient.mk _ (ringL Γ x)) = zeroL τ (v) (q x)) ∧
      (∀ x, f (Ideal.Quotient.mk _ (ringR Γ x)) = zeroR τ (v) (q x)) := by
  have hk : RingHom.ker (q) = Ideal.span {(↑(p^a) : A)} := by
    rw [precision_kernel,Nat.cast_pow]
  have H := zero_presents τ (v)
  rw [← image_balance e b a] at H
  exact reduce_equiv (basis_balance Γ e b hc) (red_onto (p:=p) a) (p^a) hk H

end PlaneDiagonal
end
