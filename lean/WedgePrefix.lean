module

public import ExteriorReduction

/-!
Moving one exterior generator to the front. These elementary
identities allow the calculation of homology on a thickening without
a sign convention for permutations of a basis.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
local notation "Λ" n:max => (⋀[R]^n P)

theorem pre_zero (n : ℕ) (w : Λ n) : prepend n (0:P) w = 0 := by
  apply Subtype.ext
  rw [prepend_val,map_zero,zero_mul]
  rfl

theorem pre_add (n : ℕ) (e f : P) (w : Λ n) :
    prepend n (e+f) w = prepend n e w + prepend n f w := by
  apply Subtype.ext
  rw [Submodule.coe_add,prepend_val,prepend_val,prepend_val,map_add,add_mul]

theorem pre_smul (n : ℕ) (a : R) (e : P) (w : Λ n) :
    prepend n (a • e) w = a • prepend n e w := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,prepend_val,prepend_val,map_smul,smul_mul_assoc]

theorem pre_self (n : ℕ) (e : P) (w : Λ n) :
    prepend (n+1) e (prepend n e w) = 0 := by
  apply Subtype.ext
  rw [prepend_val,prepend_val,← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
  rfl

theorem pre_swap (n : ℕ) (e f : P) (w : Λ n) :
    prepend (n+1) e (prepend n f w) = -prepend (n+1) f (prepend n e w) := by
  have h := pre_self n (e+f) w
  rw [pre_add,pre_add,map_add,map_add,pre_self,pre_self,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem pre_multi (n : ℕ) (v : Fin (n+1) → P) :
    exteriorPower.ιMulti R (n+1) v =
      prepend n (v 0) (exteriorPower.ιMulti R n (Matrix.vecTail v)) :=
  Subtype.ext (ExteriorAlgebra.ιMulti_succ_apply v)

theorem pre_map (n : ℕ) (π : P →ₗ[R] Q) (v : P) (w : Λ n) :
    exteriorPower.map (n+1) π (prepend n v w) =
      prepend n (π v) (exteriorPower.map n π w) := by
  induction w using span with
  | pure t =>
    rw [show prepend n v (exteriorPower.ιMulti R n t) =
        exteriorPower.ιMulti R (n+1) (Matrix.vecCons v t) from
      (pre_multi n (Matrix.vecCons v t)).symm,exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti,pre_multi]
    rfl
  | zero => simp
  | add u t hu ht => simp only [map_add,hu,ht]
  | smul r u hu => simp only [map_smul,hu]

theorem zero_map (g : P →ₗ[R] P) (w : Λ 0) : exteriorPower.map 0 g w = w := by
  induction w using span with
  | pure v =>
    rw [exteriorPower.map_apply_ιMulti,show (g ∘ v) = v from Subsingleton.elim _ _]
  | zero => simp
  | add u t hu ht => rw [map_add,hu,ht]
  | smul r u hu => rw [map_smul,hu]

theorem pre_generators (n : ℕ) (w : Λ (n+1)) (motive : (Λ (n+1)) → Prop)
    (pre : ∀ (u : P) (t : Λ n), motive (prepend n u t))
    (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (smul : ∀ a : R, ∀ u, motive u → motive (a • u)) : motive w :=
  span _ _ _ (fun v => by rw [pre_multi]; exact pre _ _) zero add smul

variable (d : P →ₗ[R] R)

theorem initial_rule (e : P) (w : Λ 0) :
    boundary d 0 (prepend 0 e w) = d e • w := by
  induction w using span with
  | pure v =>
    rw [show prepend 0 e (exteriorPower.ιMulti R 0 v) =
      exteriorPower.ιMulti R 1 (Matrix.vecCons e v) from (pre_multi _ (Matrix.vecCons e v)).symm,
      first_rule]
    rfl
  | zero => simp
  | add u t hu ht => rw [map_add,map_add,hu,ht,smul_add]
  | smul r u hu => rw [map_smul,map_smul,hu,smul_comm]

theorem pre_cycle {a b : R} (n : ℕ) (e : P) (w : Λ n)
    (hw : lower d n w ∈ Support.multiples (prior R P n) a b) :
    boundary d n (prepend n e w) - d e • w ∈ Support.multiples (Λ n) a b := by
  cases n with
  | zero => rw [initial_rule,sub_self]; exact Submodule.zero_mem _
  | succ m =>
    rw [prefix_rule,sub_right_comm,sub_self,zero_sub]
    exact Submodule.neg_mem _ (send_multiple (prepend m e) hw)

theorem pre_derivative {a b : R} (v : Q →ₗ[R] P)
    (hv : ∀ z, d (v z) ∈ Support.multiples R a b) (n : ℕ) (w : ⋀[R]^n Q) :
    lower d n (exteriorPower.map n v w) ∈ Support.multiples (prior R P n) a b := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    induction w using pre_generators with
    | pre u t =>
      rw [pre_map]
      have h := pre_cycle d n (v u) _ (ih t)
      exact (Submodule.sub_mem_iff_left _ (Support.from_coeff (hv _) _)).mp h
    | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
    | add u t hu ht => rw [map_add,map_add]; exact Submodule.add_mem _ hu ht
    | smul r u hu => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hu

end KoszulExterior
end
