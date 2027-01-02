module

public import DiagonalClasses

/-!
Identify the supported term in the exact row itself with the
degree-two kernel lattice tensored with double fractions. No early
vanishing of a class at its first denominator is assumed.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable (A : Type) [CommRing A] [Algebra A R] [Module A T] [Module A P] [Module A L]
  [IsScalarTower A R T] [IsScalarTower A R P] [IsScalarTower A R L]

theorem into_zero (i : ℕ) (z : K.Level x y i) (hz : K.into x y A i z = 0) :
    ∃ j, ∃ h : i ≤ j, K.step x y i j h z = 0 := by
  let : DirectedSystem (K.Level x y) (fun ⦃i j⦄ h => K.advance x y A i j h) := K.directed x y
  exact Module.DirectLimit.of.zero_exact (f:=K.advance x y A) hz

end Support.Low
end

noncomputable section
namespace KoszulExterior
open Support Module PlaneKoszul
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P] (d : P →ₗ[R] R)
  (A : Type) [CommRing A] [Algebra A R] [Module A P] [IsScalarTower A R P]
  {x y : R}
local notation "K" => low d

theorem zero_class (H : ∀ j : ℕ, RingTheory.Sequence.IsWeaklyRegular R [x^j,y^j])
    (i : ℕ) (z : (K).cycles (x ^ i) (y ^ i))
    (hz : (window d 2).into x y A i (Submodule.Quotient.mk (encode d _ _ z)) = 0) :
    (K).localAt x y i (Submodule.Quotient.mk z) = 0 := by
  let hq := (window d 2).into_zero x y A i (Submodule.Quotient.mk (encode d _ _ z)) hz
  obtain ⟨j,l,ht⟩ := hq
  rw [Low.step_mk,Submodule.Quotient.mk_eq_zero,encode_transition] at ht
  have hb := (encode_bounds d (H j) ((K).transition (nextPair x y i j l) z)).mp ht
  have hh : (K).step x y i j l (Submodule.Quotient.mk z) = 0 := by
    rw [Low.step_mk,Submodule.Quotient.mk_eq_zero]
    exact hb
  let a := (K).localAt x y j
  have hv := (congrArg a hh).trans (map_zero a)
  exact ((K).at_step x y i j l (Submodule.Quotient.mk z)).symm.trans hv

end KoszulExterior
end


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
set_option maxHeartbeats 1200000


open Support
namespace FullComparison


variable (F : FullComparison b g d f h 2) (hg : ∃ r : W →ₗ[D] V, r.comp g = LinearMap.id)
local notation "K" => PlaneKoszul.low d
local notation "E" => (⋀[T]^2 (J → T))
local notation "N" => H f h ⊗[D] (⋀[D]^2 V)
local notation "Z" => H f h ⊗[D] (⋀[D]^2 W)
local notation "s" => readTop f h (fullMap B) (b.exteriorPower 2) (Basis.exteriorPower 2 (Pi.basisFun T J))
local notation "j₀" => onExterior f h 2 g

include F hg in
theorem coordinates [IsNoetherianRing B] (H : SupportPair f h) :
    Coordinates b g d f h := by
  let g₀ := F.classes hg H
  let t := g₀.choose
  have ht := g₀.choose_spec
  have hj := onExterior_inj f h 2 g hg.choose hg.choose_spec
  let u := (window d 2).into (fl f) (fl h) S
  have val (i : ℕ) (z : (K).cycles (fl f ^ i) (fl h ^ i)) :
      t ((K).localAt (fl f) (fl h) i (Submodule.Quotient.mk z)) =
        F.identify hg (u i (Submodule.Quotient.mk (encode d _ _ z))) :=
    hj ((ht i z).trans (F.on_class hg i (encode d _ _ z)).symm)
  refine ⟨t,⟨?_,?_⟩,ht⟩
  · let : AddCommGroup ((K).LocalHomology (fl f) (fl h)) := Module.addCommMonoidToAddCommGroup T
    apply (injective_iff_map_eq_zero t).mpr
    intro z hz
    let h₁ := (K).representative (fl f) (fl h) T z
    let i := h₁.choose
    let w := h₁.choose_spec.choose
    have hw := h₁.choose_spec.choose_spec
    have h₂ := (val i w).symm.trans ((congrArg t hw).trans hz)
    have hc := (F.identify hg).injective (h₂.trans (map_zero _).symm)
    exact hw.symm.trans (zero_class d S (full_parameter B H) i w hc)
  intro z
  let a := (F.identify hg).symm z
  let h₁ := (window d 2).representative (fl f) (fl h) S a
  let i := h₁.choose
  let w := h₁.choose_spec.choose
  have hw := h₁.choose_spec.choose_spec
  let h₂ := decode d _ _ w
  let r := h₂.choose
  have hr := h₂.choose_spec
  have he := congrArg (fun v => u i (Submodule.Quotient.mk v)) hr
  exact ⟨_,(val i r).trans ((congrArg (F.identify hg) (he.trans hw)).trans
    ((F.identify hg).apply_symm_apply z))⟩

end FullComparison
end PlaneDiagonal
end
