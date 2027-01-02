module

public import KoszulWindows

/-!
Coefficient change on exterior powers, via the alternating universal
property. The semilinear maps preserve coefficients in the exterior
bases and commute with every differential, including the two lowest windows.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open PlaneTensor Module

variable {R S P : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
  {I : Type} (q : R →+* S)
local notation "U" => (I → R)
local notation "W" => (I → S)

theorem span (n : ℕ) (w : ⋀[R]^n P) (motive : (⋀[R]^n P) → Prop)
    (pure : ∀ v : Fin n → P, motive (exteriorPower.ιMulti R n v))
    (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (smul : ∀ a : R, ∀ u, motive u → motive (a • u)) : motive w := by
  have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := P))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem _ he => obtain ⟨v,rfl⟩ := he; exact pure v
  | zero => exact zero
  | add u v _ _ hu hv => exact add u v hu hv
  | smul r u _ hu => exact smul r u hu

def send (n : ℕ) : (⋀[R]^n U) →ₛₗ[q] (⋀[S]^n W) := by
  letI := q.toAlgebra
  let t : W [⋀^Fin n]→ₗ[R] (⋀[S]^n W) :=
    ⟨(exteriorPower.ιMulti S n).toMultilinearMap.restrictScalars R,
      fun v _ _ he hij => (exteriorPower.ιMulti S n).map_eq_zero_of_eq v he hij⟩
  let u := exteriorPower.alternatingMapLinearEquiv (t.compLinearMap (vec (B:=R)))
  exact ⟨u.toAddHom,fun a v => (u.map_smul a v).trans
    (IsScalarTower.algebraMap_smul S a (u v)).symm⟩

theorem send_pure (n : ℕ) (v : Fin n → U) :
    send q n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (fun j => q ∘ v j) := by
  let := q.toAlgebra
  let t : W [⋀^Fin n]→ₗ[R] (⋀[S]^n W) :=
    ⟨(exteriorPower.ιMulti S n).toMultilinearMap.restrictScalars R,
      fun w _ _ he hij => (exteriorPower.ιMulti S n).map_eq_zero_of_eq w he hij⟩
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (t.compLinearMap (vec (B:=R))) v

theorem send_basis [Fintype I] [LinearOrder I] (n : ℕ) (j : Set.powersetCard I n) :
    send q n ((Pi.basisFun R I).exteriorPower n j) =
      (Pi.basisFun S I).exteriorPower n j := by
  rw [exteriorPower.basis_apply,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMulti_family,send_pure]
  congr 1
  funext i k
  simp only [Function.comp_apply,Pi.basisFun_apply,Pi.single_apply]
  split <;> simp only [map_zero,map_one]

theorem send_repr [Fintype I] [LinearOrder I] (n : ℕ) (w : ⋀[R]^n U)
    (j : Set.powersetCard I n) :
    ((Pi.basisFun S I).exteriorPower n).repr (send q n w) j =
      q (((Pi.basisFun R I).exteriorPower n).repr w j) := by
  let b := (Pi.basisFun R I).exteriorPower n
  let c := (Pi.basisFun S I).exteriorPower n
  have he : send q n w = ∑ i, q (b.repr w i) • c i := by
    conv => lhs; rw [← b.sum_repr w,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ]; exact congrArg _ (send_basis q n i)
  rw [he]
  exact congrFun (c.repr_sum_self (fun i => q (b.repr w i))) j

theorem send_prepend (n : ℕ) (v : U) (w : ⋀[R]^n U) :
    send q (n+1) (prepend n v w) = prepend n (q ∘ v) (send q n w) := by
  induction w using span with
  | pure t =>
    have he : prepend n v (exteriorPower.ιMulti R n t) =
        exteriorPower.ιMulti R (n+1) (Matrix.vecCons v t) :=
      Subtype.ext (ExteriorAlgebra.ιMulti_succ_apply (Matrix.vecCons v t)).symm
    rw [he,send_pure,send_pure]
    apply Subtype.ext
    rw [exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_succ_apply,prepend_val,
      exteriorPower.ιMulti_apply_coe]
    rfl
  | zero => simp
  | add u t hu ht => simp only [map_add,hu,ht]
  | smul r u hu => simp only [map_smul,map_smulₛₗ,hu]

variable {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S}
  (hd : ∀ v : I → R, q (d v) = d' (q ∘ v))
include hd in
theorem send_boundary (n : ℕ) (w : ⋀[R]^(n+1) U) :
    send q n (boundary d n w) = boundary d' n (send q (n+1) w) := by
  induction n with
  | zero =>
    induction w using span with
    | pure v =>
      rw [first_rule,map_smulₛₗ,hd,send_pure,send_pure,first_rule]
      rfl
    | zero => simp
    | add u t hu ht => simp only [map_add,hu,ht]
    | smul r u hu => simp only [map_smul,map_smulₛₗ,hu]
  | succ k ih =>
    induction w using span with
    | pure v =>
      rw [pure_rule,map_sub,map_smulₛₗ,hd,send_prepend,ih,send_pure,send_pure,pure_rule]
      rfl
    | zero => simp
    | add u t hu ht => simp only [map_add,hu,ht]
    | smul r u hu => simp only [map_smul,map_smulₛₗ,hu]


def previous : (n : ℕ) → prior R U n →ₛₗ[q] prior S W n
  | 0 => 0
  | n+1 => send q n

def twice : (n : ℕ) → beforeTwo R U n →ₛₗ[q] beforeTwo S W n
  | 0 => 0
  | n+1 => previous q n

include hd in
theorem send_lower (n : ℕ) (w : ⋀[R]^n U) :
    previous q n (lower d n w) = lower d' n (send q n w) := by
  cases n with
  | zero => rfl
  | succ k => exact send_boundary q hd k w

include hd in
theorem send_again (n : ℕ) (w : prior R U n) :
    twice q n (again d n w) = again d' n (previous q n w) := by
  cases n with
  | zero => rfl
  | succ k => exact send_lower q hd k w

end KoszulExterior
end
