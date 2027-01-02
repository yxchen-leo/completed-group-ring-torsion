module

public import OneVariableLifting

/-!
The zeroth quotient for a normalized family of line characters.
Balancing the distinguished letter imposes precisely polynomial balance.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open RingBalance MvPowerSeries PlaneAlgebra DiagonalRegular SeriesLocal
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (a : Option I → PadicInt p)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Unit (PadicInt p)
local notation "E" => Both Unit (PadicInt p)
local notation "L" => first (PadicInt p) Unit
local notation "R" => second (PadicInt p) Unit
local notation "d" => remaining a D (symbol p)
local notation "v" => symbol p ∘ Multiplicative.ofAdd ∘ a

def equations : Ideal E := (form d).range

theorem equations_rel : equations a = RingBalance.rel (L) (R) (Set.range (v ∘ some)) := by
  have h (i : I) : d i * R ((v) (some i)) = L ((v) (some i)) - R ((v) (some i)) := by
    simp only [Function.comp_apply,remaining,relation]
    rw [sub_mul,one_mul,mul_assoc,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,mul_one]
  have hh (i : I) : (L ((v) (some i)) - R ((v) (some i))) *
      R (symbol p (Multiplicative.ofAdd (a (some i)))⁻¹) = d i := by
    rw [← h,mul_assoc]
    simp only [Function.comp_apply]
    rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,mul_one]
  rw [equations,form,Fintype.range_linearCombination,RingBalance.rel]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [← hh]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_,Set.mem_range_self i,rfl⟩)
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  change L ((v) (some i)) - R ((v) (some i)) ∈ _
  rw [← h]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))

abbrev Hzero := E ⧸ equations a
def leftEdge : S →+* Hzero a := (Ideal.Quotient.mk _).comp (L)
def rightEdge : S →+* Hzero a := (Ideal.Quotient.mk _).comp (R)

theorem present_zero (hu : a none = 1) :
    Presents (A:=S) («E»:=Hzero a) (leftEdge a) (rightEdge a) (Set.range C ∪ Set.range (v)) := by
  let h := transfer_ideal _ (equations_rel a) _
    ((canonical (MvPolynomial Unit D) S).add (Set.range (v ∘ some)))
  refine h.change ?_ ?_
  · rintro _ (⟨u,rfl⟩ | ⟨i,rfl⟩)
    · exact congrArg (Ideal.Quotient.mk _) (on_scalar D Unit u)
    cases i with
    | none =>
      simp only [Function.comp_apply,hu,symbol_generator,RingHom.comp_apply]
      exact congrArg (Ideal.Quotient.mk _)
        (by change L (1 + X ()) = R (1 + X ());rw [map_add,map_add,map_one,map_one,on_variable])
    | some j => exact h.same _ (Or.inr (Set.mem_range_self j))
  intro T _ l r hl x hx
  rcases hx with hx | ⟨i,rfl⟩
  · refine variable_balance D l r ?_ x hx
    rintro y (hy|hy)
    · exact hl _ (Or.inl hy)
    refine hl _ (Or.inr ⟨none,?_⟩)
    simp only [Function.comp_apply,hu,symbol_generator,Set.mem_singleton_iff.mp hy]
  exact hl _ (Or.inr (Set.mem_range_self (some i)))

end CyclicKoszul
end
