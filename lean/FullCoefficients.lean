module

public import FullControl
public import PrecisionReduction

/-!
Prime-power quotient on the full tensor and compatibility with
both copies of the series ring, multiplication and all generators.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra RingBalance MvPowerSeries DiagonalRegular
variable {B C : Type} [CommRing B] [CommRing C] (ρ : B →+* C)
local notation "A" => MvPowerSeries Bool B
local notation "S" => MvPowerSeries Bool C
local notation "E" => Full B
local notation "F" => Full C
local notation "q" => MvPowerSeries.map (σ:=Bool) ρ
set_option maxHeartbeats 480000

theorem image_constants (h : Function.Surjective ρ) :
    q '' Set.range (algebraMap B A) = Set.range (algebraMap C S) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨ρ a,(map_C _ _).symm⟩
  rintro ⟨c,rfl⟩
  obtain ⟨a,rfl⟩ := h c
  exact ⟨_,⟨a,rfl⟩,map_C _ _⟩

structure FullReduction (r : E →+* F) : Prop where
  left : ∀ a, r (lft B A a) = lft C S (q a)
  right : ∀ a, r (rgt B A a) = rgt C S (q a)

theorem reduce_full (h : Function.Surjective ρ) (n : ℕ) (hk : RingHom.ker (q) = Ideal.span {↑n}) :
    ∃ r : E →+* F, FullReduction ρ r ∧ Function.Surjective r ∧ RingHom.ker r = Ideal.span {↑n} := by
  obtain ⟨e,h₁,h₂⟩ := reduce_equiv (canonical B A) (series_onto ρ h) n hk
    (a:=lft C S) (b:=rgt C S) ((image_constants ρ h).symm ▸ canonical C S)
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk _),⟨h₁,h₂⟩,e.surjective.comp
    Ideal.Quotient.mk_surjective,?_⟩
  ext x
  change e (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]

namespace FullReduction
variable {ρ} {r : Full B →+* Full C} (R : FullReduction ρ r)
include R

theorem diagonal (t : E) : q (fullMap B t) = fullMap C (r t) := by
  have he : (q).comp (diag B) = (diag C).comp r := by
    apply generated B A
    · intro y
      rw [RingHom.comp_apply,RingHom.comp_apply,diag_left,R.left,diag_left]
    intro y
    rw [RingHom.comp_apply,RingHom.comp_apply,diag_right,R.right,diag_right]
  exact DFunLike.congr_fun he t

variable {G I : Type} [Group G] [Fintype I] (χ : G →* MvPowerSeries Bool B) (b : I → G)

omit [Fintype I] in
theorem send_ratio (x : G) :
    r (ratio B χ x) = ratio C ((q).toMonoidHom.comp χ) x := by
  rw [ratio,ratio,map_sub,map_one,pure,pure,map_mul,R.left,R.right]
  rfl

theorem send_form (z : I → E) :
    r (SeriesLocal.form (ratio B χ ∘ b) z) =
      SeriesLocal.form (ratio C ((q).toMonoidHom.comp χ) ∘ b) (r ∘ z) := by
  rw [SeriesLocal.form,SeriesLocal.form,Fintype.linearCombination_apply,
    Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,map_mul,Function.comp_apply,R.send_ratio]
  rfl

end FullReduction
end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries
variable (p : ℕ) [Fact p.Prime] (a : ℕ)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Full D
local notation "F" => Full (ZMod (p^a))
local notation "ρ" => PadicInt.toZModPow (p:=p) a
local notation "q" => MvPowerSeries.map (σ:=Bool) (PadicInt.toZModPow (p:=p) a)

theorem precision_full : ∃ r : E →+* F, FullReduction (ρ) r ∧
    Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p:E)^a} := by
  have h : RingHom.ker (q) = Ideal.span {↑(p^a)} := by
    rw [precision_kernel,Nat.cast_pow]
  simpa only [Nat.cast_pow] using reduce_full (ρ) (onto_power p a) (p^a) h

end PlaneDiagonal
end
