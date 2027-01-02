module

public import IntegralLines

/-!
Split the integral kernel of a two-row matrix. A left inverse
survives reduction modulo p, while truncation at any positive precision
gives honest nonnegative exponents with a divisible parameter sum.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open Module
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {J : Type} [Fintype J]
local notation "D" => ℤ_[p]

theorem plane_matrix (v : J → D × D) :
    ∃ (I : Type) (_ : Fintype I) (u w : I → J → D),
      Fintype.card J ≤ Fintype.card I + 2 ∧
      (∀ i, ∑ j, u i j • v j = 0) ∧
      (∀ i k, ∑ j, u i j * w k j = if i = k then (1:D) else 0) := by
  classical
  let f := Fintype.linearCombination D v
  have : Free D f.ker := Module.free_of_finite_type_torsion_free'
  let b := finBasis D f.ker
  obtain ⟨r,hr⟩ := IntegralLines.split_kernel f
  let u := fun i => (b i).val
  let w := fun i j => (b.coord i) (r (Pi.basisFun D J j))
  refine ⟨Fin (finrank D f.ker),inferInstance,u,w,?_,fun i => (b i).property,?_⟩
  · have h := f.finrank_range_add_finrank_ker
    have hl := f.range.finrank_le
    rw [finrank_prod,finrank_self] at hl
    rw [finrank_pi] at h
    rw [Fintype.card_fin]
    omega
  intro i k
  have e : ∑ j, u i j • Pi.basisFun D J j = u i := (Pi.basisFun D J).sum_repr _
  have he : r (u i) = b i := LinearMap.congr_fun hr (b i)
  have hh := congrArg (fun x => b.coord k (r x)) e
  simp only [map_sum,map_smul,smul_eq_mul,he,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply] at hh
  by_cases h : i = k
  · simpa [w,Basis.coord_apply,h] using hh
  simpa [w,Basis.coord_apply,h,Ne.symm h] using hh

variable {I C V : Type} [Fintype I] [Field C] [AddCommGroup V] [Module C V]

theorem reduce_rows (ρ : D →+* C) (u w : I → J → D)
    (h : ∀ i k, ∑ j, u i j * w k j = if i = k then (1:D) else 0)
    (z : J → V) (hz : LinearIndependent C z) :
    LinearIndependent C (fun i => ∑ j, ρ (u i j) • z j) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha k => ?_
  simp only [Finset.smul_sum,smul_smul] at ha
  rw [Finset.sum_comm] at ha
  simp only [← Finset.sum_smul] at ha
  have he := Fintype.linearIndependent_iff.mp hz _ ha
  have he' : ∑ j, (∑ i, a i * ρ (u i j)) * ρ (w k j) = 0 := by simp [he]
  simp only [Finset.sum_mul,mul_assoc,← map_mul] at he'
  rw [Finset.sum_comm] at he'
  simp only [← Finset.mul_sum,← map_sum,h,apply_ite ρ] at he'
  simpa using he'

omit [Fintype I] [AddCommGroup V] [Module C V] in
theorem truncation (ρ : D →+* C) [CharP C p] (u : J → D) (v : J → D × D)
    (h : ∑ j, u j • v j = 0) (n : ℕ) (hn : 0 < n) :
    ∃ a : J → ℕ, (∀ j, (a j : C) = ρ (u j)) ∧ ∃ y : D × D, ∑ j, a j • v j = (p^n) • y := by
  let a := fun j => (u j).appr n
  choose b hb using fun j => (Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (u j)))
  refine ⟨a,?_,∑ j, (-b j) • v j,?_⟩
  · intro j
    have he := congrArg ρ (hb j)
    simp only [map_sub,map_mul,map_pow,map_natCast,CharP.cast_eq_zero C p,zero_pow hn.ne',
      zero_mul,sub_eq_zero] at he
    exact he.symm
  have ha (j : J) : (a j : D) = u j + (p:D)^n * (-b j) := by
    rw [mul_neg,← hb,← sub_eq_add_neg,sub_sub_cancel]
  calc
    _ = ∑ j, (a j : D) • v j := by simp only [Nat.cast_smul_eq_nsmul]
    _ = _ := by
      simp only [ha,add_smul,mul_smul,Finset.sum_add_distrib,h,zero_add,← Finset.smul_sum,
        ← Nat.cast_pow,Nat.cast_smul_eq_nsmul]

end CurveDescent
end
