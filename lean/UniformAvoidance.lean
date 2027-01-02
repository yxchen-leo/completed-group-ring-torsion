module

public import TensorLimits
public import FiniteRowLimits
public import TorsionPlane
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
Uniform countable avoidance after arbitrary base change.
One countable exceptional set works for all modules at once, by
finite presentations and the two direct limits.
-/

@[expose] public section
noncomputable section
namespace UniformAvoidance
open TensorProduct
variable {A ι M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem finite_kernels [IsNoetherian A M] (x : ι → A)
    (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    {i | ∃ z : M, x i • z = 0 ∧ z ≠ 0}.Finite := by
  classical
  let I := {i | ∃ z : M, x i • z = 0 ∧ z ≠ 0}
  have hh (i : I) : ∃ z : M, x i • z = 0 ∧ z ≠ 0 := i.property
  choose z hz hn using hh
  let t : I → A := fun i => x i.val
  obtain ⟨s,hs⟩ := PadicBalance.finite_span (A:=A) z
  apply Set.finite_coe_iff.mp
  refine Set.finite_univ_iff.mp (s.finite_toSet.subset fun i _ => ?_)
  by_contra hi
  have hkill : (∏ j ∈ s, t j) • z i = 0 := by
    suffices ∀ v ∈ Submodule.span A (z '' (s : Set I)), (∏ j ∈ s, t j) • v = 0 from this _ (hs i)
    intro v h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,hj,rfl⟩ := hv
      obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem t hj
      rw [ha,mul_comm,mul_smul,show t j • z j = 0 from hz j,smul_zero]
    | zero => rw [smul_zero]
    | add v w _ _ hv hw => rw [smul_add,hv,hw,zero_add]
    | smul a v _ hv => rw [smul_comm,hv,smul_zero]
  have he (u : Finset I) (hu : i ∉ u) : (∏ j ∈ u, t j) • z i ≠ 0 := by
    induction u using Finset.induction_on with
    | empty => simpa using hn i
    | @insert j u hj ih =>
      rw [Finset.prod_insert hj,mul_smul,smul_comm]
      have hji : j ≠ i := fun e => hu (by simp [e])
      have hdiff := hx j i (fun h => hji (Subtype.ext h))
      have heq : t j • z i = (x j - x i) • z i := by rw [sub_smul,hz,sub_zero]
      rw [heq,smul_comm,Ne,hdiff.smul_eq_zero]
      exact ih (fun h => hu (Finset.mem_insert_of_mem h))
  exact he s hi hkill

variable (R : Type) [CommRing R] [Algebra R A]

abbrev Model (n : ℕ) (s : Finset (Fin n → R)) :=
  (Fin n → R) ⧸ Submodule.span R (s : Set (Fin n → R))

theorem uniform_finite [Countable R] [IsNoetherianRing A]
    (x : ι → A) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    ∃ E : Set ι, E.Countable ∧
      ∀ i ∉ E, ∀ (n : ℕ) (s : Finset (Fin n → R)), Regular R (x i) (Model R n s) := by
  classical
  let B (n : ℕ) (s : Finset (Fin n → R)) :=
    {i | ∃ z : A ⊗[R] Model R n s, x i • z = 0 ∧ z ≠ 0}
  have hb (n : ℕ) (s : Finset (Fin n → R)) : (B n s).Finite := by
    let := Module.Finite.base_change R A (Model R n s)
    exact finite_kernels (M:=A ⊗[R] Model R n s) x hx
  refine ⟨⋃ n, ⋃ s, B n s,Set.countable_iUnion fun n =>
    Set.countable_iUnion fun s => (hb n s).countable,?_⟩
  intro i hi n s z hz
  by_contra hn
  exact hi (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨s,z,hz,hn⟩⟩)

end UniformAvoidance
end

noncomputable section
namespace UniformAvoidance
open TensorProduct
open scoped Classical
variable {A ι : Type} [CommRing A] (R : Type) [CommRing R] [Algebra R A]

theorem from_finite_rows (x : A)
    (h : ∀ (n : ℕ) (s : Finset (Fin n → R)), Regular R x (Model R n s))
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] : Regular R x M := by
  obtain ⟨n,K,⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  let : DecidableEq (Fin n → R) := fun a b => Classical.propDecidable (a = b)
  apply equiv_regular x e
  apply equiv_regular x (byRows K)
  refine limit_regular (addRows K) x ?_
  intro s
  have hs : rows K s = Submodule.span R ((s.image Subtype.val : Finset (Fin n → R)) :
      Set (Fin n → R)) := by rw [rows,Finset.coe_image]
  unfold Piece
  rw [hs]
  exact h n _

/-- The exceptional set works simultaneously for all modules,
including those chosen after the parameter. -/
theorem universal [Countable R] [IsNoetherianRing A]
    (x : ι → A) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    ∃ E : Set ι, E.Countable ∧
      ∀ i ∉ E, ∀ (M : Type) [AddCommGroup M] [Module R M], Regular R (x i) M := by
  obtain ⟨E,hE,h⟩ := uniform_finite R x hx
  refine ⟨E,hE,fun i hi M _ _ => all_modules (x i) ?_ M⟩
  intro N _ _ _
  exact from_finite_rows R (x i) (h i hi) N

end UniformAvoidance
end
