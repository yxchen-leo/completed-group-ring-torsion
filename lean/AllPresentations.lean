module

public import FullTransport
public import FullPrecision

/-!
Supported comparison and its reduction square for an arbitrary
integral basis. Only the reference basis singles out the two axes.
The Koszul complex itself can be formed in any finite integral basis.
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
  {J : Type} [Fintype J] [LinearOrder J] (c : Basis J ℤ G)
  {x y : PadicInt p × PadicInt p}
local notation "D" => PadicInt p
local notation "L" => D ⊗[ℤ] G
local notation "v" => (Multiplicative.ofAdd ∘ c)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 360000

attribute [local irreducible] FullComparison

include hb in
theorem integral_full_basis (hne : area x y ≠ 0) (n : ℕ) :
    FullComparison (V:=↥(V e)) (W:=L) (c.baseChange D) (V e).subtype
      (form (ratio D (letters e) ∘ v)) (direction x) (direction y) n := by
  have ht := transport_full («D»:=D) (U:=↥(V e)) b c (letters e) (V e).subtype n
    (integral_full e b hb hne n)
  exact ht

include hb in
theorem finite_full_basis (hne : area x y ≠ 0) (a n : ℕ) :
    let ρ := PadicInt.toZModPow (p:=p) a
    FullComparison (V:=↥(V e)) (W:=L) (c.baseChange D) (V e).subtype
      (form (ratio (ZMod (p^a)) (changeLetters e ρ) ∘ v))
      (MvPowerSeries.map ρ (direction x)) (MvPowerSeries.map ρ (direction y)) n := by
  let ρ := PadicInt.toZModPow (p:=p) a
  have ht := transport_full («D»:=D) (U:=↥(V e)) b c (changeLetters e ρ) (V e).subtype n
    (finite_full e b hb hne a n)
  exact ht

include hb in
theorem basis_precision_comparison (hne : area x y ≠ 0) (a n : ℕ) :
    ∃ (r : Full D →+* Full (ZMod (p^a))) (R : FullReduction (PadicInt.toZModPow a) r),
      Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : Full D)^a} ∧
      (integral_full_basis e b hb c hne n).Preserves (reduceSeries p a) r R.left
        (R.send_form (letters e) v) (finite_full_basis e b hb c hne a n) (lattice_split e b hb) := by
  obtain ⟨r,R,hr,hk⟩ := precision_full p a
  refine ⟨r,R,hr,hk,?_⟩
  have ht := (integral_full_basis e b hb c hne n).preserves (reduceSeries p a) r R.diagonal R.left
    (R.send_form (letters e) v) (finite_full_basis e b hb c hne a n) (lattice_split e b hb)
    (reduceSeries_onto p a)
  exact ht

end PlaneDiagonal
end
