module

public import CorrectedSections

/-!
The full diagonal comparison, before eliminating either coordinate.
The measured image is the exterior power of the lattice cut out by
the two logarithmic derivative rows.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra SeriesLocal PrincipalParts Module RingBalance DiagonalRegular
open scoped TensorProduct
variable {B D I V W J : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]
  [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  (b : Basis J D W) (g : V →ₗ[D] W)
  {f h : MvPowerSeries Bool B} {d : (J → Full B) →ₗ[Full B] Full B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

abbrev FullSupportGroup (d : (J → T) →ₗ[T] T) (f h : S) (n : ℕ) :=
  (window d n).Supported (fl f) (fl h) S

/-- The assertion on the *full* complex. The map is prescribed on every
augmented cycle by multiplication on both factors, without projecting out
any of the exterior generators. -/
def FullComparison (d : (J → T) →ₗ[T] T) (f h : S) (n : ℕ) : Prop :=
  ∃ j : FullSupportGroup d f h n →ₗ[S] H f h ⊗[D] (⋀[D]^n W),
    Function.Injective j ∧ j.range = (onExterior f h n g).range ∧
    ∀ (k : ℕ) (z : (window d n).cycles (fl f ^ k) (fl h ^ k)),
      j ((window d n).into (fl f) (fl h) S k (Submodule.Quotient.mk z)) =
        readTop f h (fullMap B) (b.exteriorPower n)
          ((Pi.basisFun T J).exteriorPower n) k z.val.2.2.2

abbrev axesOrder (I : Type) [LinearOrder I] : LinearOrder (Bool ⊕ I) :=
  LinearOrder.lift' toLex toLex.injective

attribute [local instance] axesOrder

variable {G : Type} [Group G] (χ : G →* MvPowerSeries Bool B)
  (v : Bool ⊕ I → G)
  (hb : ∀ j, χ (v (.inl j)) = 1 + MvPowerSeries.X j)
local notation "a" => ratio B χ ∘ v


include hb in
theorem full_comparison [IsNoetherianRing B] (H : SupportPair f h)
    (c : Basis (Bool ⊕ I) D W) (r : Basis I D V) (m : I → D × D)
    (hr : ∀ i, g (r i) = c (.inr i) -
      ((m i).1 • c (.inl false) + (m i).2 • c (.inl true)))
    (hj : ∀ i, jet B false (a (.inr i)) = algebraMap D S (m i).1 ∧
      jet B true (a (.inr i)) = algebraMap D S (m i).2) (n : ℕ) :
    FullComparison c g (form a) f h n := by
  let C := standard_control χ v hb H
  let t := Pi.basisFun T (Bool ⊕ I)
  let t' := Pi.basisFun T I
  let j := C.detects c t n
  refine ⟨j.comparison,j.inj,?_,j.value⟩
  let u := c.constr D t
  have hu (i) : u (c i) = t i := c.constr_basis D t i
  refine C.full_image c t r t' g u hu ?_ n
  intro k
  obtain ⟨s,hs,hd,hz⟩ := corrected_section χ v hb H k
  refine ⟨s,hs,hd,fun i => ?_⟩
  rw [hr,map_sub,map_add,map_smul,map_smul,hu,hu,hu,
    ← IsScalarTower.algebraMap_smul T,← IsScalarTower.algebraMap_smul T (m i).2]
  have he := hz i
  rw [jetVector,(hj i).1,(hj i).2] at he
  exact he

end PlaneDiagonal
end
