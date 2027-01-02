module

public import CharacterJets
public import GroupWords

/-!
Continuous characters on the p-adic plane. Natural powers provide
closed rows at all p-adic exponents. The resulting word correction has
exact diagonal c and works modulo every power of any divisor of [α]-1,
including a primitive line parameter.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra AllOrders RingBalance CharacterJets
open scoped MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "U" => PadicInt p × PadicInt p

def unitSeries (u : U) := charHom p (Multiplicative.ofAdd u)

theorem unit_zero : unitSeries (0:U) = 1 := map_one (charHom p)

theorem unit_add (u v : U) : unitSeries (u+v) = unitSeries u * unitSeries v :=
  map_mul (charHom p) _ _

theorem unit_inv (u : U) : unitSeries (-u) * unitSeries u = 1 := by
  rw [← unit_add,neg_add_cancel,unit_zero]

theorem unit_nat (u : U) (n : ℕ) : unitSeries ((n:D) • u) = unitSeries u ^ n := by
  rw [Nat.cast_smul_eq_nsmul,unitSeries,ofAdd_nsmul,map_pow]
  rfl

theorem unit_continuous : Continuous (unitSeries (p:=p)) := by
  change Continuous (fun z : U => (unitSeries z : (Bool →₀ ℕ) → D))
  exact continuous_pi fun i => continuous_character i

theorem rows (u : U) (n : ℕ) (s : D) :
    Rows C (unitSeries u - 1) (unitSeries (-u)) (unitSeries (-(s • u))) n
      (unitSeries (s • u)) (C s) 1 := by
  let : CompactSpace A := inferInstanceAs (CompactSpace ((Bool →₀ ℕ) → D))
  refine PadicInt.denseRange_natCast.induction_on s ?_ ?_
  · apply closed_rows _ WithPiTopology.continuous_C
    · apply unit_continuous.comp
      exact (continuous_id.smul continuous_const).neg
    · apply unit_continuous.comp
      exact continuous_id.smul continuous_const
    · exact WithPiTopology.continuous_C
    exact continuous_const
  intro m
  rw [← smul_neg,unit_nat,unit_nat]
  simpa only [add_sub_cancel] using
    nat_rows (C : D →+* A) (unitSeries u - 1) (unitSeries (-u))
      (by rw [add_sub_cancel,unit_inv]) n m

def diag (B : Type) [CommRing B] : Full B →+* MvPowerSeries Bool B :=
  mu.comp (project B)

theorem diag_left {B : Type} [CommRing B] (a : MvPowerSeries Bool B) :
    diag B (lft B _ a) = a := by rw [diag,RingHom.comp_apply,project_left,mu_left]

theorem diag_right {B : Type} [CommRing B] (a : MvPowerSeries Bool B) :
    diag B (rgt B _ a) = a := by rw [diag,RingHom.comp_apply,project_right,mu_right]

theorem diag_ratio {B H : Type} [CommRing B] [Group H]
    (χ : H →* MvPowerSeries Bool B) (x : H) :
    diag B (DiagonalRegular.ratio B χ x) = 0 := by
  rw [DiagonalRegular.ratio,pure,map_sub,map_mul,map_one,diag_left,diag_right,
    ← map_mul,mul_inv_cancel,map_one,sub_self]

def direction (u : U) : A := unitSeries u - 1

theorem line_parameter (u : U) (n : ℕ) (s : D) :
    ∃ t : Full D, diag D t = C s ∧
      (lft D A (direction u))^n ∣
        SeriesLocal.diff D (charHom p) (s • u) - t * SeriesLocal.diff D (charHom p) u := by
  obtain ⟨t,he,ht⟩ := CharacterJets.realize C (lft D A) (rgt D A) (diag D)
    diag_left diag_right (balanced D A) (rows u n s)
  refine ⟨t,he,?_⟩
  rw [map_one,map_sub,map_one,add_sub_cancel,mul_comm (rgt D A (unitSeries (-u)))] at ht
  rw [direction,map_sub,map_one,SeriesLocal.diff,SeriesLocal.diff,DiagonalRegular.ratio,DiagonalRegular.ratio,pure,pure]
  exact ht

variable {G : Type} [AddCommGroup G] (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))

def letters : Multiplicative G →* A :=
  (charHom p).comp (AddMonoidHom.toMultiplicative e.toAddMonoidHom)

theorem letters_apply (x : G) : letters e (Multiplicative.ofAdd x) = unitSeries (e x) := rfl

theorem diff_letters (x : G) : SeriesLocal.diff D (letters e) x = SeriesLocal.diff D (charHom p) (e x) := by
  rw [SeriesLocal.diff,SeriesLocal.diff,DiagonalRegular.ratio,DiagonalRegular.ratio,letters,
    MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv]
  rfl

theorem line_jet {α γ : G} (s : D) (he : e γ = s • e α)
    (w : A) (hw : w ∣ direction (e α)) (n : ℕ) :
    ∃ t : Full D, diag D t = C s ∧ (lft D A w)^n ∣
        SeriesLocal.diff D (letters e) γ - t * SeriesLocal.diff D (letters e) α := by
  obtain ⟨t,ht,hs⟩ := line_parameter (e α) n s
  rw [← he] at hs
  rw [diff_letters,diff_letters]
  exact ⟨t,ht,dvd_trans (pow_dvd_pow_of_dvd (map_dvd (lft D A) hw) n) hs⟩

end PlaneDiagonal
end
