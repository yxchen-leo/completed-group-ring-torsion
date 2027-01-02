module

public import TotalDifferential
public import FullRegular
public import KoszulWindows

/-!
The two submodules used to compute the total homology of the
localized Koszul complex are the kernel and image of the stated
total differentials. This includes the two negative degrees.
-/

@[expose] public section
noncomputable section
namespace KoszulExterior
open Module Support
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
  (d : P →ₗ[R] R) (x y : R)

/-- The vertical differential leaving the bottom summand of the window. -/
def below : (n : ℕ) → beforeTwo R P n →ₗ[R] beforeTwo R P (n-1)
  | 0 => 0
  | n+1 => again d n

theorem below_zero (n : ℕ) (v : prior R P n) : below d n ((window d n).d v) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact (window d n).db v

theorem total_kernel [Free R P] [Module.Finite R P] (hx : IsSMulRegular R x) (n : ℕ) :
    (window d n).totalCycles x y =
      (Charts.differential x y (below d n) (again d n) (lower d n)).ker := by
  refine (window d n).outgoing_kernel x y (below d n) (below_zero d n) ?_
  let b := Free.chooseBasis R (beforeTwo R P (n-1))
  intro a c he
  apply b.repr.injective
  ext i
  apply hx
  simpa only [map_smul,Finsupp.smul_apply] using congrArg (fun u => b.repr u i) he

theorem total_range (n : ℕ) :
    ((window d n).totalBounds x y).map ((window d n).totalCycles x y).subtype =
      (Charts.differential x y (again d n) (lower d n) (boundary d n)).range :=
  (window d n).incoming_range x y

end KoszulExterior
end

noncomputable section
namespace PlaneDiagonal
open KoszulExterior RingBalance Support

variable {B J : Type} [CommRing B] [IsNoetherianRing B] [Fintype J]
    {f h : MvPowerSeries Bool B} (H : SupportPair f h)
    (d : (J → Full B) →ₗ[Full B] Full B)
local notation "fl" => lft B (MvPowerSeries Bool B)

include H in
theorem total_cycles (n : ℕ) :
    (window d n).totalCycles (fl f) (fl h) =
      (Charts.differential (fl f) (fl h) (below d n) (again d n) (lower d n)).ker := by
  have hx := (regular_iff.mp (full_parameter B H 1)).1
  rw [pow_one] at hx
  exact total_kernel d _ _ hx n

end PlaneDiagonal
end
