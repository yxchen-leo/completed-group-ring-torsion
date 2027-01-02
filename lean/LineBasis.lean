module

public import DifferenceBasis
public import StalkIndex

/-!
A minimum-valuation vector exists in every integral basis of the lattice
on the line. Reindexing it first produces a basis of the discrepancy space.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module IntegralLines
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (l : Met e) (b : Basis J ℤ (U e l.val))
local notation "D" => PadicInt p

/-- In every integral basis of the intersection some element has the
least valuation on the whole intersection. -/
theorem basis_minimum :
    ∃ j : J, e (b j).val ≠ 0 ∧ ∀ x : U e l.val, ∃ s : D, e x.val = s • e (b j).val := by
  obtain ⟨α,hα,h⟩ := integral_generator e l.val l.property
  choose t ht using fun j => h (b j)
  have hu : ∃ j, IsUnit (t j) := by
    by_contra! hn
    let M := IsLocalRing.maximalIdeal D
    have hm (x : U e l.val) : ∃ a ∈ M, e x.val = a • e α.val := by
      have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq];trivial
      induction hx using Submodule.span_induction with
      | mem _ hz => obtain ⟨j,rfl⟩ := hz; exact ⟨_,hn j,ht j⟩
      | zero => exact ⟨0,M.zero_mem,by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a,ha,hx⟩ := hx
        obtain ⟨c,hc,hy⟩ := hy
        exact ⟨_,M.add_mem ha hc,by rw [Submodule.coe_add,map_add,hx,hy,add_smul]⟩
      | smul n x _ hx =>
        obtain ⟨a,ha,hx⟩ := hx
        exact ⟨_,M.smul_of_tower_mem n ha,by
          rw [Submodule.coe_smul_of_tower,map_smul,hx,smul_assoc]⟩
    obtain ⟨a,ha,he⟩ := hm α
    have h₀ : (a-1) • e α.val = 0 := by rw [sub_smul,one_smul,← he,sub_self]
    rw [sub_eq_zero.mp ((smul_eq_zero.mp h₀).resolve_right hα)] at ha
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) ha
  obtain ⟨j,hj⟩ := hu
  refine ⟨j,by rw [ht];exact smul_ne_zero hj.ne_zero hα,?_⟩
  intro x
  obtain ⟨a,ha⟩ := h x
  obtain ⟨r,hr⟩ := (show t j ∣ a from hj.dvd)
  exact ⟨r,by rw [ht,ha,hr,mul_comm,mul_smul]⟩

variable [Module.Finite ℤ G] [Module.Free ℤ G]

theorem line_basis :
    ∃ (K : Type) (_ : Fintype K) (c : Basis (Option K) ℤ (U e l.val)) (s : K → D)
      (B : Basis K D (W e l.val)), e (c none).val ≠ 0 ∧
      (∀ x : U e l.val, ∃ d : D, e x.val = d • e (c none).val) ∧
      (∀ j, e (c (some j)).val = s j • e (c none).val) ∧
      ∀ j, (B j).val.val = TensorProduct.tmul ℤ (1:D) (c (some j)).val -
        s j • TensorProduct.tmul ℤ (1:D) (c none).val := by
  classical
  let b' := finBasis ℤ (U e l.val)
  obtain ⟨i,hi,ht⟩ := basis_minimum e l b'
  let K := {j // j ≠ i}
  let c := b'.reindex (Equiv.optionSubtypeNe i).symm
  have he : c none = b' i := b'.reindex_apply _ _
  rw [← he] at hi ht
  choose s hs using fun j : K => ht (c (some j))
  obtain ⟨B,hB⟩ := difference_basis e l.val c s hs hi
  refine ⟨K,inferInstance,c,s,B,hi,ht,hs,fun j => ?_⟩
  rw [hB]
  rfl

end PlaneDiagonal
end
