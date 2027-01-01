module

public import Iwasawa
public import SeriesFlat

/-!
# Axis differences in the algebraic tensor over the polynomial ring
-/

@[expose] public section

namespace PlaneAlgebra
noncomputable section
open scoped TensorProduct
open AllOrders OMA.S_mo_300445
open MvPowerSeries
variable {p : ℕ} [hp : Fact p.Prime]

def char (g : Plane p) : Integral p := iwasawa p (ge g)

theorem char_mul (g h : Plane p) : char (g*h) = char g * char h :=
  (congrArg (iwasawa p) (map_mul ge g h)).trans (map_mul _ _ _)

theorem char_one : char (1 : Plane p) = 1 :=
  (congrArg (iwasawa p) (map_one ge)).trans (map_one _)

def charHom (p : ℕ) [Fact p.Prime] : Plane p →* Integral p :=
  (iwasawa p).toAlgHom.toMonoidHom.comp ge

def ax (p : ℕ) [Fact p.Prime] (s : Bool) (a : ℤ_[p]) : Plane p :=
  if s then ver a else hor a

theorem ax_jet (s : Bool) : JetAxis (fun a => ge (ax p s a)) :=
  Bool.rec jets_hor jets_ver s

theorem jet_poly (s : Bool) (n : ℕ) (c : ℕ → ℤ_[p]) :
    realize p (cutJet (MvPolynomial.X s) n c) = cutJet (ge (axis p s) - 1) n c := by
  simp only [cutJet,map_sum,map_smul,map_pow,realize_X]

theorem ax_coordinate (s : Bool) : iwasawa p (ge (ax p s 1) - 1) = X s :=
  (map_sub _ _ _).trans
    ((congrArg₂ (· - ·) (iwasawa_axis s) (map_one _)).trans (add_sub_cancel_left _ _))

theorem axis_jets (s : Bool) (a : ℤ_[p]) : HasAxisJets s (char (ax p s a)) :=
  fun n => (ax_jet s a n).elim fun c hc => hc.elim fun u hu =>
    let P : Poly p := cutJet (MvPolynomial.X s) n c
    let h : iwasawa p (cutJet (ge (ax p s 1)-1) n c) = (P : Integral p) :=
      (congrArg (iwasawa p) (jet_poly s n c).symm).trans (on_poly P)
    ⟨P,iwasawa p u,
      (congrArg (char (ax p s a) - ·) h.symm).trans
        ((map_sub (iwasawa p) _ _).symm.trans
          ((congrArg (iwasawa p) hu).trans ((map_mul _ _ _).trans
            (congrArg (· * iwasawa p u) ((map_pow _ _ _).trans
              (congrArg (· ^ n) (ax_coordinate s)))))))⟩

def difference (g : Plane p) : Both Bool ℤ_[p] :=
  first ℤ_[p] Bool (char g) * second ℤ_[p] Bool (char g⁻¹) - 1

def parameter (p : ℕ) [Fact p.Prime] (s : Bool) : Both Bool ℤ_[p] :=
  first ℤ_[p] Bool (X s)

theorem difference_factor (g : Plane p) :
    difference g = (first ℤ_[p] Bool (char g) - second ℤ_[p] Bool (char g)) *
      second ℤ_[p] Bool (char g⁻¹) := by
  rw [difference,sub_mul,← map_mul,← char_mul,mul_inv_cancel,char_one,map_one]

def axis_division (s : Bool) (a : ℤ_[p]) : Division (parameter p s) (difference (ax p s a)) :=
  (difference_factor (ax p s a)).symm ▸
    jet_division ℤ_[p] Bool (axis_jets s a) (second ℤ_[p] Bool (char (ax p s a)⁻¹))

theorem axis_quotient (s : Bool) (a : ℤ_[p]) (n : ℕ) :
    ∃! z, (parameter p s)^n * z = difference (ax p s a) :=
  let d := axis_division s a
  ⟨d.value n,d.at_power n,d.unique n⟩

theorem completed_difference (s : Bool) (a : ℤ_[p]) :
    AdicCompletion.of (Ideal.span (Set.range (parameter p))) (Both Bool ℤ_[p])
      (difference (ax p s a)) = 0 :=
  completion_zero _ (Ideal.subset_span (Set.mem_range_self s)) (axis_division s a)

theorem ratio_mul (g h : Plane p) :
    1 + difference (g*h) = (1 + difference g)*(1 + difference h) := by
  simp only [difference, add_sub_cancel, char_mul, mul_inv_rev, map_mul,
    mul_left_comm,mul_comm]

theorem difference_one : difference (1 : Plane p) = 0 := by
  rw [difference, inv_one, char_one, map_one, map_one, mul_one, sub_self]

theorem ratio_power (g : Plane p) (n : ℕ) :
    1 + difference (g^n) = (1 + difference g)^n :=
  Nat.rec (motive := fun j => 1 + difference (g^j) = (1 + difference g)^j)
    ((congrArg (fun v => 1 + difference v) (pow_zero g)).trans
      ((congrArg (1 + ·) difference_one).trans ((add_zero _).trans (pow_zero _).symm)))
    (fun j ih => (congrArg (fun v => 1 + difference v) (pow_succ g j)).trans
      ((ratio_mul _ _).trans ((congrArg (· * (1 + difference g)) ih).trans
        (pow_succ _ _).symm))) n

theorem ratio_unit (g : Plane p) : IsUnit (1 + difference g) :=
  IsUnit.of_mul_eq_one _ ((ratio_mul g g⁻¹).symm.trans
    ((congrArg (fun v => 1 + difference v) (mul_inv_cancel g)).trans
      ((congrArg (1 + ·) difference_one).trans (add_zero _))))

theorem difference_sub (g h : Plane p) :
    difference g - difference h = (1 + difference h)*difference (g*h⁻¹) := by
  have he := ratio_mul h (g*h⁻¹)
  rw [mul_comm h, inv_mul_cancel_right, mul_add, mul_one] at he
  exact sub_eq_iff_eq_add'.mpr (add_left_cancel (he.trans (add_assoc _ _ _)))

end

end PlaneAlgebra
