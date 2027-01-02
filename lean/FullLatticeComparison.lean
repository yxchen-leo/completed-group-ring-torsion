module

public import FullComparison
public import LatticeImage
public import PrecisionReduction

/-!
Comparison on the full supported Koszul complex in every
degree, for every pair with nonzero determinant over the p-adic
field. The lattice is kept integral in the finite statement.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra IntegralLines SeriesLocal DiagonalRegular MvPowerSeries
open scoped TensorProduct
attribute [local instance] precisionAlgebra axesOrder

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
  {x y : PadicInt p × PadicInt p}
local notation "D" => PadicInt p
local notation "L" => D ⊗[ℤ] G
local notation "v" => (Multiplicative.ofAdd ∘ b)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

include hb in
omit [Fintype I] [LinearOrder I] in
theorem standard_letters (i : Bool) : letters e (v (.inl i)) = 1 + X i := by
  change unitSeries (e (b _)) = _
  rw [hb,unit_axis]

include hb in
omit [Fintype I] [LinearOrder I] in
theorem changed_letters {B : Type} [CommRing B] (ρ : D →+* B) (i : Bool) :
    changeLetters e ρ (v (.inl i)) = 1 + X i := by
  change MvPowerSeries.map ρ (letters e _) = _
  rw [standard_letters e b hb,map_add,map_one,map_X]

include hb in
theorem integral_full (hne : area x y ≠ 0) (n : ℕ) :
    FullComparison (V:=↥(V e)) (W:=L) (b.baseChange D) (V e).subtype
      (form (ratio D (letters e) ∘ v)) (direction x) (direction y) n := by
  have hj (i : I) (t : Bool) :
      jet D t ((ratio D (letters e) ∘ v) (.inr i)) = C (component p t (e (b (.inr i)))) :=
    jet_ratio t (letters e) (v (.inr i)) _ (log_character t _)
  have he := full_comparison (V:=↥(V e)) (W:=L) (V e).subtype (letters e) v
    (standard_letters e b hb) (character_pair hne) (b.baseChange D) (kernelBasis e b hb)
    (fun i => e (b (.inr i))) (kernelBasis_val e b hb) (fun i => ⟨hj i false,hj i true⟩) n
  exact he

include hb in
theorem finite_full (hne : area x y ≠ 0) (a n : ℕ) :
    let ρ := PadicInt.toZModPow (p:=p) a
    FullComparison (V:=↥(V e)) (W:=L) (b.baseChange D) (V e).subtype
      (form (ratio (ZMod (p^a)) (changeLetters e ρ) ∘ v))
      (MvPowerSeries.map ρ (direction x)) (MvPowerSeries.map ρ (direction y)) n := by
  let ρ := PadicInt.toZModPow (p:=p) a
  have hj (i : I) (t : Bool) :
      jet (ZMod (p^a)) t ((ratio _ (changeLetters e ρ) ∘ v) (.inr i)) =
        C (ρ (component p t (e (b (.inr i))))) :=
    jet_ratio t (changeLetters e ρ) (v (.inr i)) _ (log_changed t ρ _)
  have he := full_comparison (V:=↥(V e)) (W:=L) (V e).subtype (changeLetters e ρ) v
    (changed_letters e b hb ρ) (prime_power_pair hne a) (b.baseChange D) (kernelBasis e b hb)
    (fun i => e (b (.inr i))) (kernelBasis_val e b hb) (fun i => ⟨hj i false,hj i true⟩) n
  exact he

end PlaneDiagonal
end
