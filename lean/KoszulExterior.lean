module

public import KoszulLow
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
Koszul differential in all exterior degrees, by restriction of contraction at zero quadratic form. The differential is zero on each diagonal thickening.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open scoped Pointwise
open Support
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
  (d : P →ₗ[R] R)
local notation "L" n:max => (⋀[R]^n P)
local notation "c" => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R P)) d

def prepend (n : ℕ) (v : P) : L n →ₗ[R] L (n+1) :=
  ((LinearMap.mulLeft R (ExteriorAlgebra.ι R v)).comp (L n).subtype).codRestrict _ fun x => by
    change ExteriorAlgebra.ι R v * x.val ∈ (ExteriorAlgebra.ι R).range^(n+1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) x.property

theorem prepend_val (n : ℕ) (v : P) (x : L n) :
    (prepend n v x).val = ExteriorAlgebra.ι R v * x.val := rfl

theorem contraction_pure (n : ℕ) (v : Fin (n+1) → P) :
    c (ExteriorAlgebra.ιMulti R (n+1) v) ∈ L n := by
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one,
      show ExteriorAlgebra.ι R (v 0) = CliffordAlgebra.ι (0 : QuadraticForm R P) (v 0) from rfl,
      CliffordAlgebra.contractLeft_ι]
    have hm := (exteriorPower.ιMulti R 0 (fun i => Fin.elim0 i : Fin 0 → P)).property
    rw [exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_zero_apply] at hm
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ hm
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change c (CliffordAlgebra.ι (0 : QuadraticForm R P) _ * _) ∈ _
    rw [CliffordAlgebra.contractLeft_ι_mul]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _
      (exteriorPower.ιMulti R _ (Matrix.vecTail v)).property) ?_
    exact (prepend n (v 0) ⟨_,ih (Matrix.vecTail v)⟩).property

theorem contract_mem (n : ℕ) (w : L (n+1)) : c w.val ∈ L n := by
  have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (n+1) (M := P))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem _ he => obtain ⟨v,rfl⟩ := he; exact contraction_pure d n v
  | zero => rw [Submodule.coe_zero,map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [Submodule.coe_add,map_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [Submodule.coe_smul_of_tower,map_smul]; exact Submodule.smul_mem _ _ hu

def boundary (n : ℕ) : L (n+1) →ₗ[R] L n :=
  ((c).comp (L (n+1)).subtype).codRestrict _ (contract_mem d n)

theorem square_zero (n : ℕ) (w : L (n+2)) : boundary d n (boundary d (n+1) w) = 0 :=
  Subtype.ext (CliffordAlgebra.contractLeft_contractLeft d w.val)

theorem prefix_rule (n : ℕ) (v : P) (w : L (n+1)) :
    boundary d (n+1) (prepend (n+1) v w) =
      d v • w - prepend n v (boundary d n w) :=
  Subtype.ext (CliffordAlgebra.contractLeft_ι_mul d v w.val)

theorem first_rule (v : Fin 1 → P) :
    boundary d 0 (exteriorPower.ιMulti R 1 v) =
      d (v 0) • (exteriorPower.ιMulti R 0 (Matrix.vecTail v)) := by
  apply Subtype.ext
  change c (ExteriorAlgebra.ιMulti R 1 v) = _ • ExteriorAlgebra.ιMulti R 0 _
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one,
    ← Algebra.algebraMap_eq_smul_one]
  exact CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R P) d (v 0)

theorem pure_rule (n : ℕ) (v : Fin (n+2) → P) :
    boundary d (n+1) (exteriorPower.ιMulti R (n+2) v) =
      d (v 0) • exteriorPower.ιMulti R (n+1) (Matrix.vecTail v) -
      prepend n (v 0) (boundary d n (exteriorPower.ιMulti R (n+1) (Matrix.vecTail v))) := by
  rw [← prefix_rule]
  congr 1
  exact Subtype.ext (ExteriorAlgebra.ιMulti_succ_apply v)

theorem send_multiple {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) {x y : R} {w : M} (h : w ∈ multiples M x y) :
    g w ∈ multiples N x y := by
  obtain ⟨a,b,rfl⟩ := h
  rw [map_add,map_smul,map_smul]
  exact ⟨_,_,rfl⟩

theorem thin {x y : R} (hd : ∀ v, d v ∈ multiples R x y) (n : ℕ) (w : L (n+1)) :
    boundary d n w ∈ multiples (L n) x y := by
  suffices hs : ∀ v : Fin (n+1) → P,
      boundary d n (exteriorPower.ιMulti R (n+1) v) ∈ multiples (L n) x y by
    have h : (⊤ : Submodule R (L (n+1))) ≤
        (multiples (L n) x y).comap (boundary d n) := by
      rw [← exteriorPower.ιMulti_span R (n+1) P]
      exact Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact hs v)
    exact h (Submodule.mem_top (x := w))
  clear w
  induction n with
  | zero =>
    intro v
    rw [first_rule]
    exact from_coeff (hd _) _
  | succ n ih =>
    intro v
    rw [pure_rule]
    exact Submodule.sub_mem _ (from_coeff (hd _) _) (send_multiple _ (ih _))

end KoszulExterior
end
