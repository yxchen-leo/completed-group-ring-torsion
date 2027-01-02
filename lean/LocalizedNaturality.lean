module

public import LocalizedComparison
public import FullNaturality

/-!
Naturality on localized total cycles. Both squares commute with the
sign-corrected diagonal isomorphism. The determinant map and the
coefficient change are specified on arbitrary representatives.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra SeriesLocal PrincipalParts Module RingBalance DiagonalRegular
open scoped TensorProduct
variable {B D V W J : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]
  [Fintype J] [LinearOrder J]
  {b : Basis J D W} {g : V →ₗ[D] W}
  {f h : MvPowerSeries Bool B} {d : (J → Full B) →ₗ[Full B] Full B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000


namespace FullComparison
variable {n : ℕ} (F : FullComparison b g d f h n) (hg : ∃ u : W →ₗ[D] V, u.comp g = LinearMap.id)


open Support

theorem square {A A' M M' N N' P P' : Type} [CommRing A] [CommRing A']
    [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
    [AddCommGroup P] [AddCommGroup P'] [Module A M] [Module A' M'] [Module A N] [Module A' N']
    [Module A P] [Module A' P'] {φ : A →+* A'}
    (e : M ≃ₗ[A] N) (e' : M' ≃ₗ[A'] N')
    (u : M ≃ₗ[A] P) (u' : M' ≃ₗ[A'] P')
    (t : P →ₛₗ[φ] P') {x : M} {x' : M'} {y : N} {y' : N'}
    (hx : e x = y) (hx' : e' x' = y') (h : u' x' = t (u x)) :
    (((e'.symm.trans u').trans (LinearEquiv.neg A')).symm.toLinearMap.comp
      (t.comp ((e.symm.trans u).trans (LinearEquiv.neg A)).toLinearMap)) y = y' := by
  rw [← hx,← hx']
  simp [← h]

attribute [local irreducible] FullComparison totalIdentify

local notation "T₁" => Low.Total (window d n) (fl f) (fl h)
variable {x y : MvPowerSeries Bool B} (X : FullComparison b g d x y n) (U : Enlargement x y f h)
local notation "T₀" => Low.Total (window d n) (fl x) (fl y)
include F hg

def totalEnlarge : T₀ →ₗ[S] T₁ :=
  (F.totalIdentify hg).symm.toLinearMap.comp
    ((U.tensor (D:=D) (↥(⋀[D]^n V))).comp (X.totalIdentify hg).toLinearMap)

theorem total_natural (z : T₀) :
    F.totalIdentify hg (F.totalEnlarge hg X U z) =
      U.tensor _ (X.totalIdentify hg z) :=
  (F.totalIdentify hg).apply_symm_apply _

theorem total_enlarge_value (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j))
    (z : (window d n).cycles (fl x ^ i) (fl y ^ i)) :
    F.totalEnlarge hg X U (Submodule.Quotient.mk ((window d n).numerator (fl x) (fl y) i z)) =
      Submodule.Quotient.mk ((window d n).numerator (fl f) (fl h) j
        ((window d n).transition (e.send (fl)) z)) := by
  let w := (window d n).into (fl x) (fl y) S i (Submodule.Quotient.mk z)
  let v := (window d n).transition (e.send (fl)) z
  have hh := congrArg (F.identify hg) (F.enlarge_value hg X U i j e z).symm
  have ha := hh.trans (F.natural hg X U w)
  have ht := square (window d n |>.totalEquiv (fl x) (fl y) S)
    (window d n |>.totalEquiv (fl f) (fl h) S) (X.identify hg) (F.identify hg)
    (U.tensor (D:=D) (↥(⋀[D]^n V))) ((window d n).fractions_value (fl x) (fl y) S i z)
    ((window d n).fractions_value (fl f) (fl h) S j v) ha
  unfold totalEnlarge totalIdentify
  exact ht

variable {C : Type} [CommRing C] [Algebra D (MvPowerSeries Bool C)]
  (q : MvPowerSeries Bool B →ₐ[D] MvPowerSeries Bool C) (r : Full B →+* Full C)
  (comm : ∀ t, q (fullMap B t) = fullMap C (r t))
  (left : ∀ a, r (lft B (MvPowerSeries Bool B) a) = lft C (MvPowerSeries Bool C) (q a))
  {d' : (J → Full C) →ₗ[Full C] Full C}
  (compat : ∀ v, r (d v) = d' (r ∘ v))
local notation "A" => MvPowerSeries Bool C
local notation "R" => Full C
local notation "l'" => lft C (MvPowerSeries Bool C)
variable (F' : FullComparison b g d' (q f) (q h) n)
local notation "T₂" => Low.Total (window d' n) (l' (q f)) (l' (q h))

def totalReduction : T₁ →ₛₗ[q.toRingHom] T₂ :=
  (F'.totalIdentify hg).symm.toLinearMap.comp
    ((changeCoefficients q f h (↥(⋀[D]^n V))).comp (F.totalIdentify hg).toLinearMap)

theorem total_reduces (z : T₁) :
    F'.totalIdentify hg (F.totalReduction hg q F' z) = reduceTensor q f h _ (F.totalIdentify hg z) :=
  (F'.totalIdentify hg).apply_symm_apply _

include comm left compat in
theorem total_reduction_value (k : ℕ) (z : (window d n).cycles (fl f ^ k) (fl h ^ k)) :
    F.totalReduction hg q F' (Submodule.Quotient.mk ((window d n).numerator (fl f) (fl h) k z)) =
      Submodule.Quotient.mk ((window d' n).numerator (l' (q f)) (l' (q h)) k
        (send_representative r compat (power q r left f k) (power q r left h k) n z)) := by
  let w := (window d n).into (fl f) (fl h) S k (Submodule.Quotient.mk z)
  let v := send_representative r compat (power q r left f k) (power q r left h k) n z
  have hh := congrArg (F'.identify hg) (F.reduction_value q r comm left compat F' hg k z).symm
  have ha := hh.trans (F.natural_reduction q F' hg w)
  have ht := square (window d n |>.totalEquiv (fl f) (fl h) S)
    (window d' n |>.totalEquiv (l' (q f)) (l' (q h)) A) (F.identify hg) (F'.identify hg)
    (changeCoefficients q f h (↥(⋀[D]^n V))) ((window d n).fractions_value (fl f) (fl h) S k z)
    ((window d' n).fractions_value (l' (q f)) (l' (q h)) A k v) ha
  unfold totalReduction totalIdentify
  exact ht

end FullComparison
end PlaneDiagonal
end
