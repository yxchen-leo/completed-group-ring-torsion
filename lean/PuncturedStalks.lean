module

public import LineSupport

/-!
The line decomposition on the punctured plane at every p-adic precision,
including the direct sum at all positive degrees on each coordinate chart.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module Support
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
open RingBalance DiagonalRegular SeriesLocal KoszulExterior PlaneKoszul
attribute [local instance] axesOrder
variable {I : Type} [Fintype I] [LinearOrder I] (b : Basis (Bool ⊕ I) ℤ G)
  (he : Function.Injective e) (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "T" => Full (PadicInt p)
local notation "fl" => lft D A
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "δ" => ratio D (letters e) ∘ v

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 720000

variable (a : ℕ)
local notation "B" => ZMod (p^a)
local notation "W" => Full B
local notation "ρ" => PadicInt.toZModPow (p:=p) a
local notation "λ₀" => lft B (MvPowerSeries Bool B)
local notation "j" => RingHom.comp (λ₀) (MvPowerSeries.map (σ:=Bool) (ρ))
local notation "η" => ratio B (changeLetters e ρ) ∘ v
local notation "Σ₀" => linePoints e
local notation "C" => low (form (η))

include he hb in
theorem detected_finite (i : Bool) : Detected (Σ₀) (j) (η) (X i) := by
  obtain ⟨r,R,ho,hk⟩ := precision_full p a
  have h := detects_lines e b he hb r ho hk i
  have hj : r.comp fl = (j) := RingHom.ext R.left
  have hr : r ∘ δ = (η) := funext fun _ => R.send_ratio (letters e) _
  rw [hj,hr] at h
  exact h

include he hb in
theorem finite_data : (C).StalkData (Σ₀) (j) (X false) (X true) :=
  ⟨line_cover e,(detected_finite e b he hb a false).first,
    (detected_finite e b he hb a true).first,(detected_finite e b he hb a false).second⟩

/-- Every positive homology module on a coordinate open is a direct sum
over the line primes on that open. -/
def positive_stalks (i : Bool) (n : ℕ) :
    LocalizedModule (Submonoid.powers ((j) (X i))) (Positive (η) n) ≃ₗ[W]
      ((Σ₀).cut (X i)).SumAt (j) (Positive (η) n) :=
  ((detected_finite e b he hb a i).all n).principal

/-- The punctured-plane decomposition, indexed by the lines with a nonzero word. -/
def line_decomposition :
    (C).OpenOne ((j) (X false)) ((j) (X true)) 0 ≃ₗ[W]
      Π₀ l : Met e, (Σ₀).Stalk (j) (C).First (indexPoints e l) := by
  have h := (finite_data e b he hb a).decompose
  exact h.trans (DFinsupp.domLCongr (indexPoints e).symm)

theorem finite_chart (i : Bool) : (j) (X i) = λ₀ (X i) := by
  rw [RingHom.comp_apply,map_X]

include he hb in
theorem line_restriction (z : (C).First) (l : Met e) :
    line_decomposition e b he hb a
      ((C).restrictOne ((j) (X false)) ((j) (X true)) z) l =
    (Σ₀).germ (j) (C).First (point e l) z :=
  (finite_data e b he hb a).restrict z (indexPoints e l)

end PlaneDiagonal
end
