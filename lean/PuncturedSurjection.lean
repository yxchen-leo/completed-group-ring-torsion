module

public import ChartSpecialization
public import FullPunctured
public import FullCoefficients

/-!
The punctured-plane lifting lemma with the literal reduced tensor
and all three Čech components. Its source uses the integral complex.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open PlaneKoszul Support
variable {R S I : Type} [CommRing R] [CommRing S] {f : R →+* S}
  {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S}

def OpenSurjection (d : (I → R) →ₗ[R] R) (d' : (I → S) →ₗ[S] S)
    (x y : R) (x' y' : S) (f : R →+* S) : Prop :=
  ∃ g : (low d).OpenOne x y 0 →ₛₗ[f] (low d').OpenOne x' y' 0,
    Function.Surjective g ∧ ∀ i (w : (low d).near x y 0 i),
      ∃ w' : (low d').near x' y' 0 i, w'.val = chartSend f w.val ∧
        g ((low d).oneAt x y 0 i (Submodule.Quotient.mk w)) =
          (low d').oneAt x' y' 0 i (Submodule.Quotient.mk w')

theorem on_open [Fintype I] [LinearOrder I] {x y q : R} {x' y' : S}
    (ho : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {q})
    (hd : ∀ v, f (d v) = d' (f ∘ v)) (hx : f x = x') (hy : f y = y')
    (hl : Function.Surjective ((low d).openReduce x y q)) :
    OpenSurjection d d' x y x' y' f := by
  subst x' y'
  let H := chart_specializes f ho q hk hd x y
  obtain ⟨g,hg,h⟩ := H.bijective
  refine ⟨g.comp ((low d).openReduce x y q),hg.2.comp hl,?_⟩
  intro i w
  refine ⟨H.raw i ((low d).rawReduce x y q i w),rfl,?_⟩
  rw [LinearMap.comp_apply,Low.reduce_value,h]

end KoszulExterior
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module PlaneAlgebra SeriesLocal DiagonalRegular RingBalance KoszulExterior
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
theorem punctured_surjection (a : ℕ) :
    let B := ZMod (p^a)
    let ρ := PadicInt.toZModPow (p:=p) a
    ∃ r : Full D →+* Full B, FullReduction ρ r ∧
      OpenSurjection (form (ratio D (letters e) ∘ v))
        (form (ratio B (changeLetters e ρ) ∘ v)) (lft D A (X false)) (lft D A (X true))
        (lft B (MvPowerSeries Bool B) (X false)) (lft B (MvPowerSeries Bool B) (X true)) r := by
  obtain ⟨r,R,ho,hk⟩ := precision_full p a
  refine ⟨r,R,on_open ho hk (R.send_form (letters e) v) ?_ ?_ (full_lift_punctured e b he hb a)⟩
  · rw [R.left,map_X]
  rw [R.left,map_X]

end PlaneDiagonal
end
