module

public import ThickDiagonal
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
On a two-variable power series ring over a field, extract a monomial
from the first nonvanishing row. The resulting identity has an error
term divisible by one further power of the second variable.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries
variable {B : Type} [CommRing B]
local notation "S" => MvPowerSeries Bool B
local notation "x" => (X false : MvPowerSeries Bool B)
local notation "y" => (X true : MvPowerSeries Bool B)

theorem in_corner (f : S) : constantCoeff f = 0 ↔ f ∈ box 1 1 := by
  rw [box_iff]
  constructor
  · intro hf i hi hj
    have he : i = 0 := by
      ext b
      cases b <;> simp only [Finsupp.zero_apply] <;> omega
    rwa [he,coeff_zero_eq_constantCoeff_apply]
  intro h
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact h 0 (by simp) (by simp)

/-- Remove the entire power of a variable dividing a series. -/
theorem split_axis (i : Bool) {f : S} (h : f ≠ 0) :
    ∃ n : ℕ, ∃ g : S, f = X i ^ n * g ∧ ¬ X i ∣ g := by
  classical
  have hh : ∃ n, ¬ X i ^ n ∣ f := by
    by_contra! he
    apply h
    ext j
    rw [X_pow_dvd_iff.mp (he (j i + 1)) j (by omega),map_zero]
  let n := Nat.find hh
  have hn : ¬ X i ^ n ∣ f := Nat.find_spec hh
  have hp : n ≠ 0 := fun h₀ => hn (by rw [h₀,pow_zero];exact one_dvd _)
  have he : X i ^ (n-1) ∣ f := by
    by_contra hne
    exact Nat.find_min hh (show n-1 < n by omega) hne
  obtain ⟨g,hg₀⟩ := he
  refine ⟨n-1,g,hg₀,fun hg => hn ?_⟩
  rw [hg₀]
  simpa only [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)] using
    (mul_dvd_mul_left ((X i:S)^(n-1)) hg)

end PlaneDiagonal

namespace PlaneDiagonal
open MvPowerSeries
variable {k : Type} [Field k]
local notation "S" => MvPowerSeries Bool k
local notation "x" => (X false : MvPowerSeries Bool k)
local notation "y" => (X true : MvPowerSeries Bool k)

theorem first_row {g : S} (h : ¬ y ∣ g) :
    ∃ (a : ℕ) (q r : S), IsUnit q ∧ g = q*x^a + r*y := by
  classical
  have he : ∃ n, g ∉ box n 1 := by
    by_contra! he
    apply h
    exact X_dvd_iff.mpr fun i hi => (box_iff _ _ _).mp (he (i false + 1)) i (by omega)
      (by omega)
  let a := Nat.find he - 1
  have h₁ : g ∉ box (a+1) 1 := by
    have hp : Nat.find he ≠ 0 := fun h₀ => Nat.find_spec he (by rw [h₀,box_iff];simp)
    rw [show a+1 = Nat.find he by unfold a;omega]
    exact Nat.find_spec he
  have h₀ : g ∈ box a 1 := by
    by_contra hn
    have hle : Nat.find he ≤ a := Nat.find_min' he hn
    have hp : a = 0 := by unfold a at *;omega
    exact hn (by rw [hp,box_iff];simp)
  rw [box,pow_one,Ideal.mem_span_pair] at h₀
  obtain ⟨q,r,hqr⟩ := h₀
  refine ⟨a,q,r,?_,hqr.symm⟩
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  intro hz
  have hm := (in_corner q).mp hz
  rw [box,pow_one,pow_one,Ideal.mem_span_pair] at hm
  obtain ⟨s,t,hst⟩ := hm
  apply h₁
  rw [box,pow_one,Ideal.mem_span_pair]
  exact ⟨s,t*x^a+r,by rw [← hqr,← hst];ring⟩

theorem leading_term {f : S} (h : f ≠ 0) :
    ∃ (a b : ℕ) (q r : S), x^a*y^b = q*f + y^(b+1)*r := by
  obtain ⟨b,g,hg,hy⟩ := split_axis true h
  obtain ⟨a,s,t,hs,ht⟩ := first_row hy
  obtain ⟨q,hq⟩ := hs.exists_left_inv
  refine ⟨a,b,q,-(q*t),?_⟩
  rw [hg,ht]
  linear_combination -(x^a*y^b)*hq

end PlaneDiagonal
end
