module

public import ConnectingImage
public import SupportedPlane

/-!
Punctured homology in the integral lattice frame. The reduction map
on H₁ is surjective at every precision, all positive integers act
injectively on H₀, and the connecting image modulo p^a is exactly the
reduction of the line-wedge image. The chart hypotheses are proved here.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module PlaneAlgebra PlaneTorsion PlaneKoszul SeriesLocal IntegralLines DiagonalRegular
open scoped TensorProduct

theorem natRegular {p : ℕ} [Fact p.Prime] {R M : Type} [CommRing R] [Algebra (PadicInt p) R]
    [AddCommMonoid M] [Module R M] (h : IsSMulRegular M (p : R)) {n : ℕ} (hn : 0 < n) :
    IsSMulRegular M (n : R) := by
  have he : (n : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm := congrArg (algebraMap (PadicInt p) R) (PadicInt.unitCoeff_spec he)
  rw [map_mul,map_pow,map_natCast,map_natCast] at hm
  rw [hm]
  exact (((PadicInt.unitCoeff he).isUnit.map _).isSMulRegular M).mul (h.pow _)

variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  [Fintype I] [LinearOrder I] (he : Function.Injective e)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b))
local notation "x" => first D Bool (X false)
local notation "y" => first D Bool (X true)
local notation "K" => low (form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b)))
local notation "C" => lineSpan e b
attribute [local instance] diagonalAction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 600000

include he hb
theorem punctured_input :
    (K).Charts x y (p:E) (marked (C)) ∧ (K).GenericTwo x y (p:E) := by
  let : Free ℤ G := Free.of_basis b
  let : Module.Finite ℤ G := Module.Finite.of_basis b
  have ha := axes_letters e b hb
  have hi := independent_chars e he b
  refine ⟨chart_criterion p (letters e) v ha _ hi ?_,overlap p (letters e) b ha hi⟩
  intro P _ hs ht
  exact along_graph ha hi P (line_if_identified e he hs
    (fun h => ht (geometry e b he hb _ hs h)))

omit he hb [LinearOrder I] in
theorem regular_terms (I : Type) :
    IsSMulRegular E (p:E) ∧ IsSMulRegular (I → E) (p:E) := by
  let := flat_both D Bool
  have h₀ : IsSMulRegular E (p:E) :=
    (map_natCast (first D Bool) p) ▸ (scalar_regular D Bool p hp.out.ne_zero).of_flat
      («S»:=Both Bool D)
  exact ⟨h₀,fun {_ _} h => funext (fun i => h₀ (congrFun h i))⟩

theorem lift_punctured (a : ℕ) :
    Function.Surjective ((K).openReduce x y ((p:E)^a)) := by
  have inP := punctured_input e b he hb
  have hreg := regular_terms (p:=p) I
  have h' := (K).lift_open_one x y (p:E) (marked (C)) inP.1 inP.2 hreg.1 hreg.2 a
  exact h'

theorem no_punctured_torsion (n : ℕ) (hn : 0 < n) :
    IsSMulRegular ((K).OpenZero x y) (n:E) := by
  have inP := punctured_input e b he hb
  have hreg := regular_terms (p:=p) I
  have h' := (K).regular_open x y (p:E) (marked (C)) inP.1 inP.2 hreg.1 hreg.2
  have h'' := natRegular (p:=p) (R:=E) (M:=(K).OpenZero x y) h' hn
  exact h''

theorem boundary_punctured (a : ℕ) :
    (K).BoundaryImage x y ((p:E)^a) (fun i => symbol i)
      {z | z ∈ (push (B:=D) (U:=↥(⋀[D]^2 (I → D))) (V:=↥(C)) (C).subtype).range} := by
  have h' := connecting_image (tail_diagonal e b) (C) (exact_comparison e b he hb)
    ((p:E)^a) (lift_punctured e b he hb a)
  exact h'

omit he hb in
theorem exact_open_restriction (z : E ⧸ (d).range) :
    (K).openRestriction x y z = 0 ↔ z ∈ (psi (tail_diagonal e b)).range := by
  have h' := (K).openRestriction_kernel x y z
  have h'' := support_exact (tail_diagonal e b) z
  exact h'.trans h''.symm

end PlaneDiagonal
end
