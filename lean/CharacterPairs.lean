module

public import CompactDivision
public import DenseAxes

/-!
Arbitrary independent lattice pairs, including pairs with nonunit
determinant. Their powers contain elements shared by the two polynomially
balanced factors, which forces equality on each thickening.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra MvPowerSeries

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "l" => first (PadicInt p) Bool
local notation "r" => second (PadicInt p) Bool
local notation "P" => (PadicInt p × PadicInt p)

theorem powered_pair {R : Type} [CommRing R] {f h z : R} (hz : z ∈ Ideal.span {f,h})
    (n : ℕ) : ∃ k : ℕ, z^k ∈ Ideal.span {f^n,h^n} := by
  have ht : Ideal.span {f,h} ≤ (Ideal.span {f^n,h^n}).radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl|h')
    · exact ⟨n,Ideal.subset_span (Or.inl rfl)⟩
    rw [Set.mem_singleton_iff] at h'
    subst_vars
    exact ⟨n,Ideal.subset_span (Or.inr (Set.mem_singleton _))⟩
  exact ht hz

theorem in_pair (x y : P) (s t : D) :
    direction (s • x + t • y) ∈ Ideal.span {direction x,direction y} := by
  let J := Ideal.span {direction x,direction y}
  have hx : direction (s • x) ∈ J :=
    J.mem_of_dvd (direction_dvd x s) (Ideal.subset_span (Or.inl rfl))
  have hy : direction (t • y) ∈ J :=
    J.mem_of_dvd (direction_dvd y t) (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
  have h := J.add_mem hx (J.mul_mem_left (unitSeries (s • x)) hy)
  rw [show direction (s • x + t • y) =
    direction (s • x) + unitSeries (s • x) * direction (t • y) by
      unfold direction; rw [unit_add]; ring]
  exact h

theorem contain_axis {x y : P} (hne : area x y ≠ 0) (i : Bool) :
    ∃ b : ℕ, direction (((p:D)^b) • coordAxis p i) ∈ Ideal.span {direction x,direction y} := by
  obtain ⟨s,hs⟩ := divides_prime_power hne
  refine ⟨(area x y).valuation,?_⟩
  cases i
  · convert in_pair x y (s*y.2) (-s*x.2) using 2
    rw [← hs]
    apply Prod.ext <;> simp [area,coordAxis] <;> ring
  · convert in_pair x y (-s*y.1) (s*x.1) using 2
    rw [← hs]
    apply Prod.ext <;> simp [area,coordAxis] <;> ring

/-- A common element of both factors specializing to a pure coordinate
power lies in every given thickening on the left. -/
def Common (f h : A) (i : Bool) : Prop :=
  ∃ z : A, z ∈ Ideal.span {f,h} ∧ l z = r z ∧ ∃ m : ℕ, residue p z = X i ^ m

theorem common_axis {x y : P} (hne : area x y ≠ 0) (n : ℕ) (i : Bool) :
    Common (direction x^n) (direction y^n) i := by
  obtain ⟨b,hb⟩ := contain_axis hne i
  obtain ⟨k,hk⟩ := powered_pair hb n
  refine ⟨_,hk,?_,p^b*k,?_⟩
  · rw [map_pow,map_pow,direction,← Nat.cast_pow,unit_nat,unit_axis,map_sub,map_sub,
      map_one,map_one,map_pow,map_pow,map_add,map_add,on_variable,map_one,map_one]
  rw [map_pow,← special,special_pow,special,axis_parameter,residue_X,pow_mul]

theorem left_mem {B : Type} [CommRing B] {f h x : MvPowerSeries Bool B}
    (hx : x ∈ Ideal.span {f,h}) : first B Bool x ∈ Ideal.span {first B Bool f,first B Bool h} := by
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hx
  rw [← he,map_add,map_mul,map_mul]
  exact Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩

theorem common_difference {f h : A} (hx : Common f h false) (hy : Common f h true) (φ : A) :
    r φ - l φ ∈ Ideal.span {l f,l h} := by
  obtain ⟨x,hx,he,m,hx'⟩ := hx
  obtain ⟨y,hy,he',n,hy'⟩ := hy
  let J := Ideal.span {l f,l h}
  obtain ⟨Q,hq⟩ := polynomial_pair x y m n hx' hy' φ
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hq
  have ha : l (φ - Q) ∈ J := left_mem <| hab ▸
    (Ideal.span {f,h}).add_mem (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_left _ b hy)
  have hb : r (φ - Q) ∈ J := by
    rw [← hab,map_add,map_mul,map_mul,← he,← he']
    exact J.add_mem (J.mul_mem_left _ (left_mem hx)) (J.mul_mem_left _ (left_mem hy))
  have hs := J.sub_mem hb ha
  rwa [map_sub,map_sub,on_polynomial,sub_sub_sub_cancel_right] at hs

end PlaneDiagonal
end
