module

public import AdaptedLines
public import FullRegular

/-!
The chosen equation of the line acts regularly before the quotient by a
power of that equation, even after reduction of the coefficient ring.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis J ℤ G)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "δ" => SeriesLocal.diff D (letters e)
local notation "d" => form (δ ∘ b)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000
open RingTheory.Sequence
variable {I K : Type} [Fintype I] [Fintype K]
  (i : Bool) (s : PadicInt p) (c : Basis (Option I ⊕ Option K) ℤ G)
  (hc : Adapted e i s c)

local notation "α" => c (Sum.inr none)
local notation "w" => special (graph i s)
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "X₀" => fl (direction (e α))


include hc in
omit [Fintype J] [Fintype I] [Fintype K] in
theorem first_direction : area (e α) (coordAxis p (!i)) ≠ 0 := by
  obtain ⟨u,hu,he⟩ := hc.2.2.1
  rw [he]
  cases i <;> simp [area,coordAxis,graph,hu]

include hc in
omit [Fintype J] [Fintype I] [Fintype K] in
theorem first_regular (a n : ℕ) {r : T →+* Full (ZMod (p^a))}
    (hr : FullReduction (PadicInt.toZModPow a) r) :
    IsSMulRegular (J → Full (ZMod (p^a))) (r ((X₀)^n)) := by
  have h := prime_power_pair (first_direction e i s c hc) a
  have hm := ((isWeaklyRegular_cons_iff _ _ _).mp (full_parameter _ h n)).1
  rw [map_pow,hr.left]
  exact IsSMulRegular.pi (fun _ => hm)

end PlaneDiagonal
end
