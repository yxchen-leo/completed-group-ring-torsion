module

public import PolynomialRegular
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.Flat

/-!
A flatness criterion at a contracted prime. Retaining all but one
independent character in the residue field reduces the polynomial algebra
to a localization of a one-variable polynomial ring over a field.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open Module
open scoped nonZeroDivisors Polynomial

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem flat_pid [IsDomain R] [IsPrincipalIdealRing R] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) : f.Flat := by
  let := f.toAlgebra
  have h : Module.IsTorsionFree R S := isTorsionFree_iff_algebraMap_injective.mpr hf
  change Module.Flat R S
  infer_instance

theorem through_pid [IsDomain T] [IsPrincipalIdealRing T] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (M : Submonoid R) [Algebra R T] [IsLocalization M T]
    (hu : ∀ x ∈ M, IsUnit (f x)) : f.Flat := by
  have hu' (x : M) := hu x x.property
  let g := IsLocalization.lift (S:=T) hu'
  have he : g.comp (algebraMap R T) = f := RingHom.ext fun _ => IsLocalization.lift_eq hu' _
  have hi : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff hu').mpr
    intro x y
    constructor
    · intro h
      rw [← he,RingHom.comp_apply,RingHom.comp_apply,h]
    intro h
    rw [hf h]
  rw [← he]
  exact (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T M)).comp (flat_pid g hi)

theorem polynomial_flat [IsDomain R] [IsDomain S] (f : R[X] →+* S)
    (hf : Function.Injective f) (hu : ∀ r ≠ (0:R), IsUnit (f (Polynomial.C r))) :
    f.Flat := by
  let := Polynomial.algebra R (FractionRing R)
  let := Polynomial.isLocalization R⁰ (FractionRing R)
  refine through_pid (T:=(FractionRing R)[X]) f hf (R⁰.map Polynomial.C) ?_
  rintro _ ⟨r,hr,rfl⟩
  exact hu r (mem_nonZeroDivisors_iff_ne_zero.mp hr)

open MvPolynomial
variable {I J k : Type} [Field k]

theorem full_flat [Algebra k S] [IsDomain S] (v : I → S)
    (h : AlgebraicIndependent k v) (hu : ∀ r ≠ 0, IsUnit ((aeval (R:=k) v) r)) :
    (aeval (R:=k) v).Flat :=
  through_pid (T:=FractionRing (MvPolynomial I k)) _ h (MvPolynomial I k)⁰
    (fun x hx => hu x (mem_nonZeroDivisors_iff_ne_zero.mp hx))

theorem rename_coeff (e : Option J ≃ I) (p : MvPolynomial J k) :
    ((renameEquiv k e.symm).trans (optionEquivLeft k J)).symm (Polynomial.C p) =
      rename (e ∘ some) p := by
  let q := ((renameEquiv k e.symm).trans (optionEquivLeft k J)).symm
  have he : q.toRingHom.comp Polynomial.C = (rename (R:=k) (e ∘ some)).toRingHom := by
    apply ringHom_ext
    · intro r
      change q (Polynomial.C (C r)) = rename _ (C r)
      simp [q,optionEquivLeft_symm_C_C]
    · intro i
      change q (Polynomial.C (X i)) = rename _ (X i)
      simp [q,optionEquivLeft_symm_C_X]
  exact DFunLike.congr_fun he p

theorem one_missing [Algebra k S] [IsDomain S] (v : I → S)
    (h : AlgebraicIndependent k v) (e : Option J ≃ I)
    (hu : ∀ r ≠ 0, IsUnit ((aeval (R:=k) (v ∘ e ∘ some)) r)) :
    (aeval (R:=k) v).Flat := by
  let q := (renameEquiv k e.symm).trans (optionEquivLeft k J)
  let f := (aeval (R:=k) v).toRingHom.comp q.symm.toRingHom
  have hi : Function.Injective f := fun _ _ he => q.symm.injective (h he)
  have hc : f.Flat := by
    refine polynomial_flat _ hi ?_
    intro r hr
    change IsUnit (aeval (R:=k) v (q.symm (Polynomial.C r)))
    rw [show q.symm (Polynomial.C r) = _ from rename_coeff e r,aeval_rename]
    exact hu r hr
  have he : (aeval (R:=k) v).toRingHom = f.comp q.toRingHom :=
    RingHom.ext fun x => (congrArg (aeval v) (q.symm_apply_apply x)).symm
  change (aeval (R:=k) v).toRingHom.Flat
  rw [he]
  exact (RingHom.Flat.of_bijective q.bijective).comp hc

theorem eval_under [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (v : I → R)
    (r : MvPolynomial I k) :
    aeval (f ∘ v) r = f (aeval v r) := by
  have he : aeval (R:=k) (f ∘ v) = f.comp (aeval v) :=
    algHom_ext fun i => by simp
  exact DFunLike.congr_fun he r

theorem unit_at [Algebra k R] (P : Ideal R) [P.IsPrime] {v : I → R}
    (h : AlgebraicIndependent k (Ideal.Quotient.mk P ∘ v)) (r : MvPolynomial I k) (hr : r ≠ 0) :
    IsUnit (aeval (algebraMap R (Localization.AtPrime P) ∘ v) r) := by
  rw [show algebraMap R (Localization.AtPrime P) ∘ v =
    (IsScalarTower.toAlgHom k R (Localization.AtPrime P)) ∘ v from rfl,eval_under]
  apply (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr
  intro he
  apply hr
  apply h
  rw [map_zero]
  exact (eval_under (Ideal.Quotient.mkₐ k P) v r).trans (Ideal.Quotient.eq_zero_iff_mem.mpr he)

/-- At most one coordinate is missing from a transcendence basis. -/
def Almost (k : Type) [Field k] [Algebra k S] (v : I → S) : Prop :=
  AlgebraicIndependent k v ∨ ∃ j, AlgebraicIndependent k (v ∘ (Subtype.val : {i // i ≠ j} → I))

theorem prime_flat [Algebra k R] [IsDomain R] (P : Ideal R) [P.IsPrime] (v : I → R)
    (h : AlgebraicIndependent k v) (ht : Almost k (Ideal.Quotient.mk P ∘ v)) :
    (aeval (R:=k) (algebraMap R (Localization.AtPrime P) ∘ v)).Flat := by
  classical
  have hi : AlgebraicIndependent k (algebraMap R (Localization.AtPrime P) ∘ v) :=
    h.map (f:=IsScalarTower.toAlgHom k R (Localization.AtPrime P))
      (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors).injOn
  rcases ht with h₁ | ⟨j,h₁⟩
  · exact full_flat _ hi (unit_at P h₁)
  refine one_missing _ hi (Equiv.optionSubtypeNe j) ?_
  have he : (Equiv.optionSubtypeNe j) ∘ some =
      (Subtype.val : {i // i ≠ j} → I) := funext (Equiv.optionSubtypeNe_some j)
  rw [he]
  exact unit_at P (v:=v ∘ Subtype.val) h₁

end DiagonalRegular
end
