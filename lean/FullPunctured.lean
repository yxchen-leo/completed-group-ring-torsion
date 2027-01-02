module

public import PuncturedProjection
public import ProjectedBoundary
public import FullLatticeComparison
public import PuncturedHomology

/-!
Integral lifting and the connecting image for the unshortened
Koszul complex. Line wedges are read in the basis of the kernel lattice.
Both chart numerators and the overlap lift at every precision.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module PlaneAlgebra PlaneTorsion PlaneKoszul SeriesLocal IntegralLines
open DiagonalRegular RingBalance Support
open scoped TensorProduct

variable {B : Type} [CommRing B] [IsNoetherianRing B] {I : Type} [Fintype I]

theorem axially_exact {G : Type} [Group G] (χ : G →* MvPowerSeries Bool B)
    (b : Bool ⊕ I → G) (hb : ∀ j, χ (b (.inl j)) = 1 + X j) :
    (Axes.drop (project B) (ratio B χ ∘ b) (project_zero B χ b hb)).Exact :=
  Axes.exact_drop _ (project_onto B) (project_ker B χ b hb)
    (regular_iff.mp (project_regular B χ b hb)).2

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  [LinearOrder I] (he : Function.Injective e)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "T" => Full (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (ratio D (letters e) ∘ v)
local notation "x" => lft D A (X false)
local notation "y" => lft D A (X true)
local notation "K" => low (d)
local notation "C" => lineSpan e b
attribute [local instance] diagonalAction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 720000

theorem full_regular : IsSMulRegular T (p:T) := by
  let := flat_full D
  exact (map_natCast (lft D A) p) ▸ (scalar_regular D Bool p hp.out.ne_zero).of_flat
    («S»:=Full D)

include he hb
theorem full_cancel : (K).Cancels x y (p:T) := by
  let H := axially_exact (letters e) v (standard_letters e b hb)
  have h := punctured_input e b he hb
  have hr := regular_terms (p:=p) I
  refine H.cancel x y _ full_regular ?_
  rw [map_natCast,project_left,project_left]
  exact (low _).cancel_open _ _ _ _ h.1 h.2 hr.1 hr.2

theorem full_lift_punctured (a : ℕ) :
    Function.Surjective ((K).openReduce x y ((p:T)^a)) :=
  (K).lift_of_cancel x y _ (full_cancel e b he hb) a

theorem full_no_punctured_torsion (n : ℕ) (hn : 0 < n) :
    IsSMulRegular ((K).OpenZero x y) (n:T) := by
  have h := (K).regular_of_cancel x y _ (full_cancel e b he hb)
  have h' := natRegular (p:=p) (R:=T) (M:=(K).OpenZero x y) h hn
  exact h'

omit he hb

local notation "L" => ⋀[T]^2 (Bool ⊕ I → T)
local notation "W" => ⋀[D]^2 (I → D)
local notation "F" => PrincipalParts.Plane D ⊗[D] W

abbrev diagonalFullAction : Module T (F) := Module.compHom (F) (diag D)
attribute [local instance] diagonalFullAction

def fullSymbol (i : ℕ) (w : L) : F :=
  symbol i ((wedges (project D)).map (exteriorPower.map 2 Axes.tail w))

include he hb in
theorem full_boundary_punctured (a : ℕ) :
    (K).BoundaryImage x y ((p:T)^a) fullSymbol
      {z | z ∈ (push (B:=D) (U:=↥W) (V:=↥(C)) (C).subtype).range} := by
  let π := Axes.drop (project D) (ratio D (letters e) ∘ v)
    (project_zero D (letters e) v (standard_letters e b hb))
  have H := axially_exact (letters e) v (standard_letters e b hb)
  have hh : (low (form (tailRel D (letters e) v))).Reading (project D x) (project D y) reader := by
    rw [project_left,project_left]
    exact reading (tail_diagonal e b)
  have heq := exact_comparison e b he hb
  refine π.boundary_projection («F»:=F) (fun _ _ => rfl) reader H _ hh _
    (full_lift_punctured e b he hb a) all_symbols ?_
  intro i w
  change symbol i w ∈ (push (B:=D) (U:=↥W) (V:=↥(C)) (C).subtype).range ↔ _
  rw [← heq.kernel,LinearMap.mem_ker,psi_zero,project_left,project_left]
  rfl

end PlaneDiagonal
end
