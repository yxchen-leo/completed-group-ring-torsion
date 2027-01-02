module

public import GraphPrimes
public import CharacterIndependence

/-!
Every nonzero p-adic direction factors through a primitive graph.
The surviving transverse characters are linearly independent over
the prime field, hence independent transverse words give algebraically
independent images on the graph.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module
variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "U" => PadicInt p × PadicInt p
local notation "S" => MvPowerSeries Bool (ZMod p)

def component (p : ℕ) [Fact p.Prime] (i : Bool) :
    (PadicInt p × PadicInt p) →ₗ[PadicInt p] PadicInt p :=
  if i then LinearMap.snd _ _ _ else LinearMap.fst _ _ _

def slope (i : Bool) (c : D) : (U) →ₗ[D] D :=
  component p (!i) - c • component p i

theorem component_axis (i : Bool) (s : D) :
    component p i (s • coordAxis p i) = s := by
  cases i <;> simp [coordAxis,component]

theorem axis_one (i : Bool) (s : D) : component p i (graph i s) = 1 := by
  cases i <;> simp [coordAxis,graph,component]

theorem graph_ne (i : Bool) (s : D) : graph i s ≠ 0 := by
  intro he
  have hh := axis_one i s
  rw [he,map_zero] at hh
  exact zero_ne_one hh

theorem split_graph (i : Bool) (s : D) (u : U) :
    u = component p i u • graph i s + slope i s u • coordAxis p (!i) := by
  cases i <;> ext <;> simp [coordAxis,graph,slope,component] <;> ring

theorem valuation_divides {x y : D} (hx : x ≠ 0) (h : x.valuation ≤ y.valuation) :
    x ∣ y := by
  by_cases hy : y = 0
  · rw [hy];exact dvd_zero _
  obtain ⟨s,hs⟩ := divides_prime_power hx
  have h₁ : x ∣ (p:D)^x.valuation := ⟨s,hs.symm.trans (mul_comm _ _)⟩
  exact h₁.trans ((pow_dvd_pow (p:D) h).trans
    ⟨_,(PadicInt.unitCoeff_spec hy).trans (mul_comm _ _)⟩)

theorem factor_graph {u : U} (hu : u ≠ 0) :
    ∃ (i : Bool) (c a : D), a ≠ 0 ∧ u = a • graph i c := by
  obtain ⟨x,y⟩ := u
  have hx (h : x ≠ 0) (hd : x ∣ y) :
      ∃ (i : Bool) (c a : D), a ≠ 0 ∧ (x,y) = a • graph i c := by
    obtain ⟨c,rfl⟩ := hd
    exact ⟨false,c,x,h,by ext <;> simp [graph,coordAxis]⟩
  have hy (h : y ≠ 0) (hd : y ∣ x) :
      ∃ (i : Bool) (c a : D), a ≠ 0 ∧ (x,y) = a • graph i c := by
    obtain ⟨c,rfl⟩ := hd
    exact ⟨true,c,y,h,by ext <;> simp [graph,coordAxis]⟩
  by_cases h : x = 0
  · exact hy (fun he => hu (by rw [h,he];rfl)) (h ▸ dvd_zero _)
  by_cases h' : y = 0
  · exact hx h (h' ▸ dvd_zero _)
  rcases le_total x.valuation y.valuation with hl | hl
  · exact hx h (valuation_divides h hl)
  exact hy h' (valuation_divides h' hl)

theorem contains_graph {P : Ideal S} [hp : P.IsPrime] {u : U} (hu : u ≠ 0)
    (h : special u ∈ P) : ∃ (i : Bool) (s : D), special (graph i s) ∈ P := by
  obtain ⟨i,s,a,ha,rfl⟩ := factor_graph hu
  obtain ⟨t,ht⟩ := special_pow_dvd (graph i s) ha
  exact ⟨i,s,hp.mem_of_pow_mem _ (ht.symm ▸ P.mul_mem_right t h)⟩

def axisUnit (i : Bool) : Multiplicative D →* S where
  toFun x := symbolUnit (x.toAdd • coordAxis p i)
  map_one' := by
    change residue p (unitSeries ((0:D) • coordAxis p i)) = 1
    rw [zero_smul,unit_zero,map_one]
  map_mul' x y := by
    simp only [symbolUnit,toAdd_mul,add_smul,unit_add,map_mul]

theorem axisUnit_independent (P : Ideal S) [P.IsPrime] (i : Bool) (hi : X i ∉ P) :
    LinearIndependent k (Ideal.Quotient.mk P ∘ axisUnit i ∘ Multiplicative.ofAdd) := by
  let f : D → S := fun s => symbolUnit (s • coordAxis p i)
  have h : LinearIndependent k f := symbol_independent.comp (fun s => s • coordAxis p i)
    (by
      intro x y he
      have he' := congrArg (component p i) he
      rwa [component_axis,component_axis] at he')
  apply linearIndependent_iff'.mpr
  intro T g hs
  apply (linearIndependent_iff'.mp h) T g
  refine column_injective i P hi ?_ ?_
  · intro n
    exact Submodule.sum_mem _ (fun s _ => (columns i n).smul_mem _ (one_axis i s n))
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.mkₐ_eq_mk k,map_sum]
  simp only [map_smul,Ideal.Quotient.mkₐ_eq_mk]
  exact hs

theorem graph_restrict {P : Ideal S} {i : Bool} {s : D}
    (h : special (graph i s) ∈ P) (u : U) :
    Ideal.Quotient.mk P (symbolUnit u) =
      Ideal.Quotient.mk P (axisUnit (!i) (Multiplicative.ofAdd (slope i s u))) := by
  obtain ⟨t,ht⟩ := special_dvd (graph i s) (component p i u)
  have he : Ideal.Quotient.mk P (symbolUnit (component p i u • graph i s)) = 1 := by
    rw [← sub_eq_zero,← map_one (Ideal.Quotient.mk _),← map_sub,
      Ideal.Quotient.eq_zero_iff_mem,symbolUnit,← map_one (residue p),← map_sub]
    change special (component p i u • graph i s) ∈ P
    exact ht.symm ▸ P.mul_mem_right t h
  have hj : symbolUnit u = symbolUnit (component p i u • graph i s) *
      symbolUnit (slope i s u • coordAxis p (!i)) := by
    simp only [symbolUnit,← map_mul,← unit_add,← split_graph]
  rw [hj,map_mul,he,one_mul]
  rfl

variable {G L : Type} [AddCommGroup G] [Fintype L] (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))

def transverseMap (i : Bool) (s : D) : G →ₗ[ℤ] D :=
  ((slope i s).restrictScalars ℤ).comp e

theorem independent_off (P : Ideal S) [P.IsPrime] {i : Bool} {s : D}
    (hs : ∃ j : Bool, X j ∉ P) (h : special (graph i s) ∈ P)
    (b : L → G) (hb : LinearIndependent ℤ (transverseMap e i s ∘ b)) :
    AlgebraicIndependent k (Ideal.Quotient.mk P ∘ reduced p (letters e) ∘
      Multiplicative.ofAdd ∘ b) := by
  let f := (Ideal.Quotient.mk P).toMonoidHom.comp (axisUnit (!i))
  have he : Ideal.Quotient.mk P ∘ reduced p (letters e) ∘ Multiplicative.ofAdd ∘ b =
      f ∘ Multiplicative.ofAdd ∘ (transverseMap e i s ∘ b) :=
    funext fun j => graph_restrict h (e (b j))
  rw [he]
  exact independent_values f (axisUnit_independent P _ (graph_avoids hs h)) hb

end PlaneDiagonal
end
