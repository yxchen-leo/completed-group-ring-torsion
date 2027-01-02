module

public import PrimitiveDirections
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Tactic.LinearCombination
public import GraphCharacters

/-!
Continuous powers satisfy the logarithmic derivative formula, also
after reduction of coefficients. Differentiation in the right variables
of the full tensor gives a derivation along the diagonal. We use its
negative so the two axial entries evaluate to the usual coordinate vectors.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra AllOrders RingBalance
open scoped MvPowerSeries.WithPiTopology
variable {B C₀ : Type} [CommRing B] [CommRing C₀] (i : Bool)

theorem partial_map (ρ : B →+* C₀) (u : MvPowerSeries Bool B) :
    pderiv i (MvPowerSeries.map ρ u) = MvPowerSeries.map ρ (pderiv i u) := by
  ext n
  simp only [coeff_pderiv,coeff_map,map_mul,map_add,map_natCast,map_one]

variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "U" => PadicInt p × PadicInt p

theorem partial_continuous : Continuous (pderiv i : A → A) := by
  change Continuous (fun u : A => (pderiv i u : (Bool →₀ ℕ) → D))
  apply continuous_pi
  intro m
  change Continuous (fun u : A => coeff m (pderiv i u))
  simp only [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff D _).mul continuous_const


theorem partial_axis (j : Bool) (s : D) :
    (1+X i) * pderiv i (unitSeries (s • coordAxis p j)) =
      C (if j=i then s else 0) * unitSeries (s • coordAxis p j) := by
  refine PadicInt.denseRange_natCast.induction_on s ?_ ?_
  · apply isClosed_eq
    · exact continuous_const.mul ((partial_continuous i).comp
        (unit_continuous.comp (continuous_id.smul continuous_const)))
    apply Continuous.mul _ (unit_continuous.comp (continuous_id.smul continuous_const))
    by_cases h : j = i
    · simp only [ite_eq_left h]; exact WithPiTopology.continuous_C
    simp only [ite_eq_right h]
    exact continuous_const
  intro n
  rw [unit_nat,unit_axis,pderiv_pow,map_add,pderiv_one,zero_add]
  by_cases h : j = i
  · rw [ite_eq_left h,h,pderiv_X_self,map_natCast]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      ring
  rw [ite_eq_right h,pderiv_X_of_ne h,map_zero,mul_zero,mul_zero,zero_mul]

theorem log_character (u : U) :
    (1+X i) * pderiv i (unitSeries u) = C (component p i u) * unitSeries u := by
  have hu := congrArg unitSeries (build_axes u)
  rw [unit_add] at hu
  rw [hu,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,
    mul_left_comm (1+X i),partial_axis,mul_left_comm (1+X i),partial_axis]
  cases i <;> simp [component] <;> ring

theorem log_changed (ρ : D →+* B) (u : U) :
    (1+X i) * pderiv i (MvPowerSeries.map ρ (unitSeries u)) =
      C (ρ (component p i u)) * MvPowerSeries.map ρ (unitSeries u) := by
  have h := congrArg (MvPowerSeries.map ρ) (log_character i u)
  rw [map_mul,map_mul,map_add,map_one,map_X,map_C] at h
  rw [partial_map,h]

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra AllOrders RingBalance DiagonalRegular
open scoped TensorProduct
variable {B : Type} [CommRing B] (i : Bool)
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
local notation "fr" => rgt B (MvPowerSeries Bool B)

/-- Negative right logarithmic derivative, followed by multiplication. -/
def jet (B : Type) [CommRing B] (i : Bool) : Full B →ₗ[B] MvPowerSeries Bool B :=
  (-(1+X i) : MvPowerSeries Bool B) •
    ((LinearMap.mul' B _).comp (TensorProduct.map LinearMap.id (pderiv i).toLinearMap))

theorem jet_pure (u v : S) :
    jet B i (u ⊗ₜ[B] v) = -(1+X i) * (u * pderiv i v) := by
  simp only [jet,LinearMap.smul_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearMap.mul'_apply,smul_eq_mul]
  rfl

theorem jet_left (u : S) : jet B i (fl u) = 0 := by
  change jet B i (u ⊗ₜ[B] (1:S)) = 0
  rw [jet_pure,pderiv_one,mul_zero,mul_zero]

theorem jet_right (u : S) : jet B i (fr u) = -(1+X i) * pderiv i u := by
  change jet B i ((1:S) ⊗ₜ[B] u) = _
  rw [jet_pure,one_mul]

theorem diag_mul (u v : S) : diag B (u ⊗ₜ[B] v) = u*v := by
  rw [show u ⊗ₜ[B] v = fl u * fr v by
    change _ = (u ⊗ₜ[B] (1:S)) * ((1:S) ⊗ₜ[B] v)
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],map_mul,diag_left,diag_right]

theorem jet_mul (u v : T) :
    jet B i (u*v) = diag B u * jet B i v + diag B v * jet B i u := by
  induction u using TensorProduct.inductionOn with
  | add u t hu ht => rw [add_mul,map_add,map_add,map_add,hu,ht]; ring
  | tmul u t =>
    induction v using TensorProduct.inductionOn with
    | add v s hv hs => rw [mul_add,map_add,map_add,map_add,hv,hs]; ring
    | tmul v s =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,jet_pure,jet_pure,jet_pure,diag_mul,diag_mul,
        Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring

theorem jet_one : jet B i 1 = 0 := by
  simpa only [map_one] using jet_left i (1:S)

theorem jet_ratio {G : Type} [Group G] (χ : G →* S) (z : G) (t : B)
    (ht : (1+X i) * pderiv i (χ z) = C t * χ z) :
    jet B i (ratio B χ z) = C t := by
  have hh : χ z * χ z⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have he := congrArg (pderiv i) hh
  rw [Derivation.leibniz,pderiv_one,smul_eq_mul,smul_eq_mul] at he
  rw [ratio,pure,map_sub,jet_one,sub_zero,jet_mul,diag_left,jet_left,jet_right,mul_zero,add_zero]
  calc
    _ = (1+X i) * pderiv i (χ z) * χ z⁻¹ := by linear_combination -(1+X i)*he
    _ = C t := by rw [ht,mul_assoc,hh,mul_one]

theorem jet_axis {G : Type} [Group G] (χ : G →* S) (z : G) (j : Bool)
    (hz : χ z = 1 + X j) :
    jet B i (ratio B χ z) = if i=j then 1 else 0 := by
  rw [show (if i=j then (1:S) else 0) = C (if i=j then (1:B) else 0) by split <;> simp]
  apply jet_ratio
  rw [hz,map_add,pderiv_one,zero_add]
  by_cases he : i = j
  · rw [ite_eq_left he,he,pderiv_X_self,map_one,mul_one,one_mul]
  rw [ite_eq_right he,pderiv_X_of_ne (Ne.symm he),map_zero,mul_zero,zero_mul]

end PlaneDiagonal
end
