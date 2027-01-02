module

public import GridCoordinates
public import IntegralGrid

/-!
The integral entries T of Section 2 in the polynomial tensor of the
power example. The horizontal rows use the exact binomial remainder.
The mixed rows include their vertical unit, whose diagonal value is one.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open PlaneDiagonal PlaneAlgebra SeriesLocal PlaneKoszul PlaneTensor
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (k : ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
local notation "u" => embed t (same k)
local notation "b" => basis 2
local notation "x" => (MvPowerSeries.X false : S)
local notation "y" => (MvPowerSeries.X true : S)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 460000

def leftJet (i : Fin 2) := axis_division false (A t 2 i.succ)
def rightJet (i : Fin 2) := axis_division true (-B t 2 i.succ)

def rAxis (i : Fin 2) := difference (ax p false (A t 2 i.succ))
def tAxis (i : Fin 2) := difference (ax p true (-B t 2 i.succ))

def gAxis (i : Fin 2) := (IntegralGrid.binomial_remainder (p^k) (rAxis t i)).choose

def horizontalRow (p : ℕ) [Fact p.Prime] (i : Fin 2) :=
  Pi.basisFun (Both Bool (PadicInt p)) (Tail 2) (.inl i)

def mixedRow (i : Fin 2) := (1 + tAxis t i) • Pi.basisFun E (Tail 2) (.inr i)

theorem diff_coeff (z : Word 2) :
    PlaneAlgebra.diff (letters u) (.ofAdd z) = difference (.ofAdd (u z)) := by
  rw [PlaneAlgebra.diff,letters_apply,← ofAdd_neg,letters_apply,map_neg]
  rfl

theorem row_eval (i : Tail 2) :
    gridForm t k (Pi.basisFun E _ i) = difference (.ofAdd (u (b (.inr i)))) := by
  rw [gridForm,DiagonalRegular.form_basis,tail_apply,Function.comp_apply,diff_coeff]

theorem horizontal_eq (i : Fin 2) :
    gridForm t k (horizontalRow p i) = rAxis t i * (↑(p^k : ℕ) + rAxis t i * gAxis t k i) := by
  have ha : Multiplicative.ofAdd (u (b (.inr (.inl i)))) =
      ax p false (A t 2 i.succ) ^ (p^k) := by
    rw [u_image]
    change _ = (Multiplicative.ofAdd (A t 2 i.succ,(0:D))) ^ (p^k)
    rw [← ofAdd_nsmul,Prod.smul_mk,nsmul_eq_mul,smul_zero,Nat.cast_pow]
    rfl
  rw [horizontalRow,row_eval,ha,← add_sub_cancel_left 1 (difference _),ratio_power]
  have hh := (IntegralGrid.binomial_remainder (p^k) (rAxis t i)).choose_spec
  change _ - 1 = (↑(p^k : ℕ)) * _ + _ ^ 2 * gAxis t k i at hh
  refine hh.trans ?_
  ring

theorem mixed_eq (i : Fin 2) : gridForm t k (mixedRow t i) = rAxis t i - tAxis t i := by
  have ha : Multiplicative.ofAdd (u (b (.inr (.inr i)))) =
      ax p false (A t 2 i.succ) * (ax p true (-B t 2 i.succ))⁻¹ := by
    rw [w_image]
    change _ = Multiplicative.ofAdd (A t 2 i.succ,(0:D)) *
      (Multiplicative.ofAdd ((0:D),-B t 2 i.succ))⁻¹
    rw [← ofAdd_neg,← ofAdd_add,show -((0:D),-B t 2 i.succ) = ((0:D),B t 2 i.succ) by simp,
      Prod.mk_add_mk,add_zero,zero_add]
  rw [mixedRow,map_smul,row_eval,ha,rAxis,tAxis,difference_sub,smul_eq_mul]

theorem vertical_diagonal (i : Fin 2) : mu (1 + tAxis t i) = 1 := by
  have hz : mu (tAxis t i) = 0 := diagonal_diff (charHom p) (ax p true (-B t 2 i.succ))
  rw [map_add,map_one,hz,add_zero]

/-- Both indices are the actual exponents of the two denominators. -/
def T (j l : ℕ) : E := gridEntry (parameter p false ^ j)
  ((leftJet t 0).value j) ((leftJet t 1).value j)
  ((rightJet t 0).value l) ((rightJet t 1).value l) (gAxis t k 0) (gAxis t k 1)

def oriented := primitiveTop ((p^k : ℕ) : E)
  (horizontalRow p 0) (horizontalRow p 1) (mixedRow t 0) (mixedRow t 1)

theorem grid_lift (j l : ℕ) :
    ∃ a c, (low (gridForm t k)).Cycle (parameter p false ^ j) (parameter p true ^ l)
      (T t k j l) a c (oriented t k) := by
  have h₁ (i : Fin 2) : parameter p false ^ j * (leftJet t i).value j = rAxis t i :=
    (leftJet t i).at_power j
  have h₂ (i : Fin 2) : parameter p true ^ l * (rightJet t i).value l = tAxis t i :=
    (rightJet t i).at_power l
  exact grid_cycle (gridForm t k) _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [h₁,horizontal_eq]) (by rw [h₁,horizontal_eq])
    (by rw [h₁,h₂,mixed_eq]) (by rw [h₁,h₂,mixed_eq])

end PowerPlane
end
