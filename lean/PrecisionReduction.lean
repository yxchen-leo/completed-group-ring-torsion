module

public import LatticeImage

/-!
Actual coefficient quotients on the polynomially balanced tensor
at all p-adic precisions. Both factors, diagonal multiplication and
the character differential commute with the quotient maps.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra RingBalance MvPowerSeries
variable {B C : Type} [CommRing B] [CommRing C] (ρ : B →+* C)
local notation "A" => MvPowerSeries Bool B
local notation "S" => MvPowerSeries Bool C
local notation "E" => Both Bool B
local notation "F" => Both Bool C
local notation "q" => MvPowerSeries.map (σ:=Bool) ρ

theorem series_onto (h : Function.Surjective ρ) : Function.Surjective (q) := by
  intro a
  choose f hf using fun i => h (coeff i a)
  exact ⟨f,MvPowerSeries.ext fun i => (coeff_map _ _ _).trans (hf i)⟩

theorem image_polys (h : Function.Surjective ρ) : q '' polys B = polys C := by
  have he (P : MvPolynomial Bool B) : q (P : A) = (MvPolynomial.map ρ P : S) :=
    MvPowerSeries.ext fun i => (coeff_map _ _ _).trans
      ((congrArg ρ (MvPolynomial.coeff_coe P i)).trans
        ((MvPolynomial.coeff_map _ _ _).symm.trans (MvPolynomial.coeff_coe _ _).symm))
  ext x
  constructor
  · rintro ⟨_,⟨P,rfl⟩,rfl⟩
    exact ⟨MvPolynomial.map ρ P,(he P).symm⟩
  rintro ⟨P,rfl⟩
  obtain ⟨Q,rfl⟩ := MvPolynomial.map_surjective _ h P
  exact ⟨_,⟨Q,rfl⟩,he Q⟩

structure Reduction (r : E →+* F) : Prop where
  left : ∀ a, r (first B Bool a) = first C Bool (q a)
  right : ∀ a, r (second B Bool a) = second C Bool (q a)

theorem reduce_both (h : Function.Surjective ρ) (n : ℕ) (hk : RingHom.ker (q) = Ideal.span {↑n}) :
    ∃ r : E →+* F, Reduction ρ r ∧ Function.Surjective r ∧ RingHom.ker r = Ideal.span {↑n} := by
  obtain ⟨e,h₁,h₂⟩ := reduce_equiv (polynomial_tensor B) (series_onto ρ h) n hk
    (a:=first C Bool) (b:=second C Bool) ((image_polys ρ h).symm ▸ polynomial_tensor C)
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk _),⟨h₁,h₂⟩,e.surjective.comp
    Ideal.Quotient.mk_surjective,?_⟩
  ext x
  change e (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]

namespace Reduction
variable {ρ} {r : Both Bool B →+* Both Bool C} (R : Reduction ρ r)
include R

theorem diagonal (t : E) : q (mu t) = mu (r t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    have ht : TensorProduct.tmul (MvPolynomial Bool B) a b =
        first B Bool a * second B Bool b := by
      change _ = TensorProduct.tmul (MvPolynomial Bool B) a (1:A) *
        TensorProduct.tmul (MvPolynomial Bool B) (1:A) b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [ht,map_mul,mu_left,mu_right,map_mul,map_mul,R.left,R.right,map_mul,mu_left,mu_right]

variable {G I : Type} [Group G] [Fintype I] (χ : G →* MvPowerSeries Bool B) (b : Bool ⊕ I → G)

omit [Fintype I] in
theorem send_diff (x : G) :
    r (PlaneAlgebra.diff χ x) = PlaneAlgebra.diff ((q).toMonoidHom.comp χ) x := by
  rw [PlaneAlgebra.diff,map_sub,map_one,map_mul,R.left,R.right]
  rfl

theorem send_form (z : I → E) :
    r (SeriesLocal.form (tailRel B χ b) z) =
      SeriesLocal.form (tailRel C ((q).toMonoidHom.comp χ) b) (r ∘ z) := by
  rw [tail_system,tail_system,system,system,Fintype.linearCombination_apply,
    Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,map_mul,R.send_diff]
  rfl

end Reduction

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra MvPowerSeries
variable (p : ℕ) [Fact p.Prime] (a : ℕ)
local notation "D" => PadicInt p
local notation "k" => ZMod (p^a)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "S" => MvPowerSeries Bool (ZMod (p^a))
local notation "E" => Both Bool (PadicInt p)
local notation "F" => Both Bool (ZMod (p^a))
local notation "ρ" => PadicInt.toZModPow (p:=p) a
local notation "q" => MvPowerSeries.map (σ:=Bool) (PadicInt.toZModPow (p:=p) a)

theorem onto_power : Function.Surjective (ρ) := fun x =>
  ⟨x.val,(map_natCast _ _).trans (ZMod.natCast_zmod_val x)⟩

theorem precision_kernel : RingHom.ker (q) = Ideal.span {(p:A)^a} := by
  simp only [ker_map_of_fg _ (Ideal.fg_of_isNoetherianRing _),PadicInt.ker_toZModPow,
    Ideal.map_span,Set.image_singleton,map_pow,map_natCast]

theorem precision_both : ∃ r : E →+* F, Reduction (ρ) r ∧
    Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p:E)^a} := by
  have h : RingHom.ker (q) = Ideal.span {↑(p^a)} := by
    rw [precision_kernel,Nat.cast_pow]
  simpa only [Nat.cast_pow] using reduce_both (ρ) (onto_power p a) (p^a) h

abbrev precisionAlgebra : Algebra D S :=
  ((algebraMap k S).comp (ρ)).toAlgebra

attribute [local instance] precisionAlgebra

def reduceSeries : A →ₐ[D] S where
  __ := q
  commutes' c := by
    change MvPowerSeries.map (ρ) (C c) = C (ρ c)
    rw [map_C]

theorem reduceSeries_onto : Function.Surjective (reduceSeries p a) :=
  series_onto (ρ) (onto_power p a)

end PlaneDiagonal
end
