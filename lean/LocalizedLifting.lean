module

public import PuncturedSurjection
public import LocalizedRow

/-!
The lifting lemma on the localized chart modules with all three
components specified, and integral torsion-freeness in degree zero.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open PlaneKoszul Support
variable {R S I : Type} [CommRing R] [CommRing S] {f : R →+* S}
  {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S}


def ChartSurjection (d : (I → R) →ₗ[R] R) (d' : (I → S) →ₗ[S] S)
    (x y : R) (x' y' : S) (f : R →+* S) : Prop :=
  ∃ g : (low d).ChartOne x y →ₛₗ[f] (low d').ChartOne x' y',
    Function.Surjective g ∧ ∀ i (w : (low d).near x y 0 i),
      ∃ z : (low d').ChartCycles x' y', z.val = Charts.chartAt x' y' i (chartSend f w.val) ∧
        g (Submodule.Quotient.mk ((low d).chartOneAt x y i w)) =
          Submodule.Quotient.mk z

theorem change_value {M N P Q : Type} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [AddCommMonoid Q] [Module R M] [Module R P] [Module S N] [Module S Q]
    (e : M ≃ₗ[R] P) (e' : N ≃ₗ[S] Q) (g : M →ₛₗ[f] N)
    {a : M} {b : N} {u : P} {v : Q} (ha : e a = u) (hb : e' b = v) (h : g a = b) :
    e'.toLinearMap.comp (g.comp e.symm.toLinearMap) u = v := by
  simp [← ha,h,hb]

set_option maxHeartbeats 450000 in
theorem OpenSurjection.charts {x y : R} {x' y' : S}
    (h : OpenSurjection d d' x y x' y' f) : ChartSurjection d d' x y x' y' f := by
  let g := h.choose
  have hg := h.choose_spec.1
  have ht := h.choose_spec.2
  let e := (low d).oneEquiv x y
  let e' := (low d').oneEquiv x' y'
  refine ⟨e'.toLinearMap.comp (g.comp e.symm.toLinearMap),
    e'.surjective.comp (hg.comp e.symm.surjective),?_⟩
  intro i w
  let v := (ht i w).choose
  have hv := (ht i w).choose_spec.1
  have he := (ht i w).choose_spec.2
  refine ⟨(low d').chartOneAt x' y' i v,congrArg (Charts.chartAt x' y' i) hv,?_⟩
  have hx : e ((low d).oneAt x y 0 i (Submodule.Quotient.mk w)) =
      Submodule.Quotient.mk ((low d).chartOneAt x y i w) := (low d).one_value x y i w
  have hy : e' ((low d').oneAt x' y' 0 i (Submodule.Quotient.mk v)) =
      Submodule.Quotient.mk ((low d').chartOneAt x' y' i v) := (low d').one_value x' y' i v
  exact change_value e e' g hx hy he

end KoszulExterior
end

noncomputable section
namespace PlaneDiagonal
open PlaneKoszul MvPowerSeries Module PlaneAlgebra SeriesLocal DiagonalRegular RingBalance KoszulExterior
attribute [local instance] axesOrder

variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (he : Function.Injective e) (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 720000

include he hb in
theorem localized_lifting (a : ℕ) :
    let B := ZMod (p^a)
    let ρ := PadicInt.toZModPow (p:=p) a
    ∃ r : Full D →+* Full B, FullReduction ρ r ∧
      ChartSurjection (form (ratio D (letters e) ∘ v))
        (form (ratio B (changeLetters e ρ) ∘ v)) (lft D A (X false)) (lft D A (X true))
        (lft B (MvPowerSeries Bool B) (X false)) (lft B (MvPowerSeries Bool B) (X true)) r := by
  have h := punctured_surjection e b he hb a
  exact ⟨h.choose,h.choose_spec.1,OpenSurjection.charts h.choose_spec.2⟩

include he hb in
theorem localized_regular (m : ℕ) (hm : 0 < m) :
    IsSMulRegular ((low (form (ratio D (letters e) ∘ v))).ChartZero
      (lft D A (X false)) (lft D A (X true))) (m:Full D) := by
  let j := (low (form (ratio D (letters e) ∘ v))).zeroEquiv (lft D A (X false)) (lft D A (X true))
  intro u w h
  apply j.symm.injective
  apply full_no_punctured_torsion e b he hb m hm
  exact (map_smul j.symm (m:Full D) u).symm.trans
    ((congrArg j.symm h).trans (map_smul j.symm (m:Full D) w))

end PlaneDiagonal
end
