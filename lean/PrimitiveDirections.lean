module

public import LineCharacters
public import MarkedWedges

/-!
Primitive graph parameters on the p-adic plane. Axial powers factor
integrally in a unit direction. In the other direction the required
radical containment uses Frobenius on the special fiber.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

variable (p : ℕ) [Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "U" => PadicInt p × PadicInt p

theorem unit_axis (i : Bool) : unitSeries (coordAxis p i) = 1 + X i := by
  cases i
  · exact iwasawa_axis false
  exact iwasawa_axis true

theorem axis_parameter (i : Bool) : direction (coordAxis p i) = X i := by
  rw [direction,unit_axis,add_sub_cancel_left]

variable {p}

theorem unit_const_scalar (u : U) (hu : constantCoeff (unitSeries u) = 1) (s : D) :
    constantCoeff (unitSeries (s • u)) = 1 := by
  refine PadicInt.denseRange_natCast.induction_on s ?_ ?_
  · exact isClosed_eq ((WithPiTopology.continuous_constantCoeff D).comp
      (unit_continuous.comp (continuous_id.smul (continuous_const (y:=u))))) continuous_const
  intro n
  rw [unit_nat,map_pow,hu,one_pow]

theorem build_axes (u : U) :
    u = u.1 • coordAxis p false + u.2 • coordAxis p true := by
  ext <;> simp [coordAxis]

theorem unit_const (u : U) : constantCoeff (unitSeries u) = 1 := by
  have h (i : Bool) : constantCoeff (unitSeries (coordAxis p i)) = 1 := by
    rw [unit_axis,map_add,map_one,constantCoeff_X,add_zero]
  rw [build_axes u,unit_add,map_mul,unit_const_scalar _ (h false),
    unit_const_scalar _ (h true),mul_one]

theorem direction_corner (u : U) : direction u ∈ box 1 1 := by
  rw [← in_corner,direction,map_sub,unit_const,map_one,sub_self]

theorem direction_dvd (u : U) (s : D) : direction u ∣ direction (s • u) := by
  obtain ⟨a,b,g,h,hg,_⟩ := rows u 1 s
  have he := congrArg constantCoeff hg
  simp only [unit_const,map_add,map_mul,map_sub,map_one,constantCoeff_C,
    sub_self,zero_mul,add_zero] at he
  exact ⟨g,by rw [direction,direction,hg,← he,map_one,add_sub_cancel_left]⟩

local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)

def special (u : U) : S := residue p (direction u)

theorem special_pow (u : U) (m : ℕ) :
    special (((p:D)^m) • u) = special u ^ (p^m) := by
  let : CharP S p := CharP.of_ringHom_of_ne_zero (C : k →+* S) p
    (Fact.out (p:=Nat.Prime p)).ne_zero
  rw [special,special,direction,direction,← Nat.cast_pow,unit_nat,map_sub,map_pow,
    map_one,map_sub,map_one,sub_pow_char_pow,one_pow]

theorem special_dvd (u : U) (s : D) : special u ∣ special (s • u) :=
  map_dvd (residue p) (direction_dvd u s)

theorem divides_prime_power {s : D} (hs : s ≠ 0) : ∃ t : D, t*s = (p:D)^s.valuation := by
  refine ⟨↑(PadicInt.unitCoeff hs)⁻¹,?_⟩
  calc
    _ = ↑(PadicInt.unitCoeff hs)⁻¹ *
        (↑(PadicInt.unitCoeff hs) * (p:D)^s.valuation) :=
      congrArg (↑(PadicInt.unitCoeff hs)⁻¹ * ·) (PadicInt.unitCoeff_spec hs)
    _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]

theorem special_pow_dvd (u : U) {s : D} (hs : s ≠ 0) :
    special (s • u) ∣ special u ^ (p^s.valuation) := by
  obtain ⟨t,ht⟩ := divides_prime_power hs
  rw [← special_pow,← ht,← smul_smul]
  exact special_dvd _ _

theorem direction_add (u v : U) :
    direction (u+v) = direction u * unitSeries v + direction v := by
  rw [direction,direction,direction,unit_add]
  ring

def graph (i : Bool) (c : D) : U := coordAxis p i + c • coordAxis p (!i)

theorem coord_in (i : Bool) (c : D) :
    X i ∈ Ideal.span {X (!i),direction (graph i c)} := by
  obtain ⟨v,hv⟩ := direction_dvd (coordAxis p (!i)) c
  rw [axis_parameter] at hv
  rw [Ideal.mem_span_pair]
  refine ⟨-v * unitSeries (coordAxis p i),1,?_⟩
  rw [graph,add_comm (coordAxis p i),direction_add,hv,axis_parameter]
  ring

theorem graph_cross (i : Bool) (c : D) :
    Cross (X false) (X true) (p:A) (direction (graph i c)) := by
  cases i
  · by_cases hc : c = 0
    · exact .inl (by simp [graph,hc,axis_parameter])
    refine .inr ⟨?_,.inr (Ideal.le_radical (coord_in false c))⟩
    have hd := special_pow_dvd (coordAxis p true) hc
    unfold special at hd
    rw [axis_parameter] at hd
    obtain ⟨v,hv⟩ := hd
    obtain ⟨s,rfl⟩ := residue_onto p v
    let t := direction (c • coordAxis p true)
    have ht : (X true:A) ^ (p^c.valuation) - t*s ∈ Ideal.span {(p:A)} := by
      rw [← residue_kernel,RingHom.mem_ker,map_sub,sub_eq_zero,map_pow,map_mul]
      exact hv
    have hu : t ∈ Ideal.span {X false,direction (graph false c)} := by
      rw [Ideal.mem_span_pair]
      refine ⟨-unitSeries (c • coordAxis p true),1,?_⟩
      rw [graph,direction_add,axis_parameter]
      simp only [Bool.not_false,t]
      ring
    refine Ideal.mem_radical_iff.mpr ⟨p^c.valuation,?_⟩
    exact Submodule.mem_sup.mpr ⟨t*s,Ideal.mul_mem_right _ _ hu,_,ht,add_sub_cancel _ _⟩
  have h := coord_in true c
  exact .inr ⟨Ideal.le_radical (Submodule.mem_sup_left h),.inl (Ideal.le_radical h)⟩

end PlaneDiagonal
end
