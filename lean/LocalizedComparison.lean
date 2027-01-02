module

public import TotalIsomorphism
public import KoszulTotal
public import FullEnlargement

/-!
The exterior-power comparison in every degree on the localized
Čech total complex. Its value is the diagonal image of the actual
overlap fraction in any presentation of that fraction.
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

local notation "K" => window d n
local notation "U" => Support.Low.Total (window d n) (fl f) (fl h)
local notation "Z" => Support.Low.totalCycles (window d n) (fl f) (fl h)
local notation "q" => Support.Low.totalEquiv (window d n) (fl f) (fl h) S

theorem transport_sign {A M N V W : Type} [CommRing A] [AddCommMonoid M] [AddCommGroup N]
    [AddCommGroup V] [AddCommGroup W] [Module A M] [Module A N] [Module A V] [Module A W]
    (e : M ≃ₗ[A] N) (u : M ≃ₗ[A] V) (v : V →ₗ[A] W) {x : M} {y : N} {w : W}
    (hy : e x = y) (hw : v (u x) = w) :
    v (((e.symm.trans u).trans (LinearEquiv.neg A)) y) = -w := by
  rw [← hy,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.neg_apply,map_neg,hw]

def totalIdentify : U ≃ₗ[S] H f h ⊗[D] (⋀[D]^n V) :=
  ((q).symm.trans (F.identify hg)).trans (LinearEquiv.neg S)

include F hg in
theorem total_class (k : ℕ) (z : (K).cycles (fl f ^ k) (fl h ^ k)) :
    onExterior f h n g (F.totalIdentify hg
      (Submodule.Quotient.mk ((K).numerator (fl f) (fl h) k z))) =
      readTop f h (fullMap B) (b.exteriorPower n)
        ((Pi.basisFun T J).exteriorPower n) k (-z.val.2.2.2) := by
  let a := (K).into (fl f) (fl h) S k (Submodule.Quotient.mk z)
  have he : q a = Submodule.Quotient.mk ((K).numerator (fl f) (fl h) k z) :=
    (K).fractions_value (fl f) (fl h) S k z
  have hh := transport_sign (q) (F.identify hg) (onExterior f h n g) he (F.on_class hg k z)
  exact hh.trans (map_neg _ _).symm

open Support

theorem same_fractions {R P M : Type} [CommRing R] [AddCommGroup P] [Module R P] (t : R)
    (u : ℕ → P → M) (hu : ∀ i j v, u (i+j) (t^j • v) = u i v)
    (i j : ℕ) (v w : P) (h : Charts.frac t i v = Charts.frac t j w) : u i v = u j w := by
  rw [← Charts.shift t i j v,← Charts.shift t j i w,add_comm j i] at h
  obtain ⟨k,hk⟩ := Charts.equal _ _ h
  rw [← hu i j v,← hu j i w,add_comm j i,← hu (i+j) k,← hu (i+j) k]
  rw [hk k le_rfl]

theorem total_read {R T₀ P L Q M : Type} [CommRing R] [AddCommGroup T₀] [AddCommGroup P]
    [AddCommGroup L] [AddCommGroup Q] [Module R T₀] [Module R P] [Module R L] [Module R Q]
    (B₀ : Low R T₀ P L Q) (x y : R) (test : B₀.Total x y → M) (u : ℕ → L → M)
    (hu : ∀ i j v, u (i+j) ((x*y)^j • v) = u i v)
    (ht : ∀ i z, test (Submodule.Quotient.mk (B₀.numerator x y i z)) = u i (-z.val.2.2.2))
    (z : B₀.totalCycles x y) (k : ℕ) (w : L)
    (hw : z.val.2.2.2 = Charts.frac (x*y) k w) :
    test (Submodule.Quotient.mk z) = u k w := by
  obtain ⟨i,v,rfl⟩ := B₀.total_rep x y z
  exact (ht i v).trans (same_fractions _ u hu i k _ _ ((map_neg _ _).trans hw))

include F hg in
theorem total_overlap (z : Z) (k : ℕ) (w : ⋀[T]^n (J → T))
    (hw : z.val.2.2.2 = Charts.frac (fl f * fl h) k w) :
    onExterior f h n g (F.totalIdentify hg (Submodule.Quotient.mk z)) =
      readTop f h (fullMap B) (b.exteriorPower n)
        ((Pi.basisFun T J).exteriorPower n) k w := by
  let e := (Pi.basisFun T J).exteriorPower n
  refine total_read (K) (fl f) (fl h) (fun a => onExterior f h n g (F.totalIdentify hg a))
    (fun j => ⇑(readTop f h (fullMap B) (b.exteriorPower n) e j)) ?_
    (F.total_class hg) z k w hw
  intro r s t
  rw [← map_mul,← map_pow]
  exact readTop_grows f h (fullMap B) (b.exteriorPower n) e r s t

end FullComparison
end PlaneDiagonal
end
