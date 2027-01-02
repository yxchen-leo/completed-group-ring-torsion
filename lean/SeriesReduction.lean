module

public import RingPresentations
public import SeriesFlat
public import Mathlib.RingTheory.MvPowerSeries.Ideal

/-!
Reduction of the polynomial tensor over a p-adic coefficient ring.
The proof is uniform in the variables and records both structure maps.
-/

@[expose] public section
noncomputable section
namespace SeriesReduction
open PlaneAlgebra RingBalance MvPowerSeries
open scoped TensorProduct

variable (ι : Type) (p : ℕ) [Fact p.Prime]
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "A" => MvPowerSeries ι (PadicInt p)
local notation "S" => MvPowerSeries ι (ZMod p)
local notation "E" => Both ι (PadicInt p)
local notation "F" => Both ι (ZMod p)

def polys (ι B : Type) [CommRing B] := Set.range (algebraMap (MvPolynomial ι B) (MvPowerSeries ι B))

def residue : A →+* S := MvPowerSeries.map PadicInt.toZMod

theorem residue_onto : Function.Surjective (residue ι p) := by
  intro f
  refine ⟨(fun d => ((coeff d f).val : D)),?_⟩
  exact MvPowerSeries.ext fun i => (MvPowerSeries.coeff_map PadicInt.toZMod i _).trans
    ((map_natCast _ _).trans (ZMod.natCast_zmod_val _))

theorem residue_kernel : RingHom.ker (residue ι p) = Ideal.span {(p : A)} := by
  simp only [residue,MvPowerSeries.ker_map_of_fg _ (Ideal.fg_of_isNoetherianRing _),
    PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,
    map_natCast]

theorem residue_polys : residue ι p '' polys ι D = polys ι k := by
  have he (P : MvPolynomial ι D) : residue ι p (P : A) =
      (MvPolynomial.map PadicInt.toZMod P : S) :=
    MvPowerSeries.ext fun i => (MvPowerSeries.coeff_map _ _ _).trans
      ((congrArg PadicInt.toZMod (MvPolynomial.coeff_coe P i)).trans
        ((MvPolynomial.coeff_map _ _ _).symm.trans (MvPolynomial.coeff_coe _ _).symm))
  ext x
  constructor
  · rintro ⟨_,⟨P,rfl⟩,rfl⟩
    exact ⟨MvPolynomial.map PadicInt.toZMod P,(he P).symm⟩
  rintro ⟨P,rfl⟩
  have hs : Function.Surjective (PadicInt.toZMod (p:=p)) := fun y =>
    ⟨y.val,(map_natCast _ _).trans (ZMod.natCast_zmod_val y)⟩
  obtain ⟨Q,rfl⟩ := MvPolynomial.map_surjective _ hs P
  exact ⟨_,⟨Q,rfl⟩,he Q⟩

theorem both_reduction : ∃ f : E →+* F, Function.Surjective f ∧
    RingHom.ker f = Ideal.span {(p : E)} ∧
    (∀ x, f (first D ι x) = first k ι (residue ι p x)) ∧
    (∀ x, f (second D ι x) = second k ι (residue ι p x)) := by
  obtain ⟨e,h₁,h₂⟩ := reduce_equiv (canonical (MvPolynomial ι D) A) (residue_onto ι p) _ (residue_kernel ι p)
    («a»:=first k ι) (b:=second k ι)
    ((residue_polys ι p).symm ▸ canonical (MvPolynomial ι k) S)
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk _),e.surjective.comp
    Ideal.Quotient.mk_surjective,?_,h₁,h₂⟩
  ext x
  change e (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]

end SeriesReduction
end
