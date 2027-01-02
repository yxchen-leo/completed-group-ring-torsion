module

public import KoszulWindows
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
After eliminating the two coordinate entries, supported homology
in total degree n-2 is naturally an exterior module of principal parts.
The coefficient ring for the lattice can be kept fixed when passing
to a finite coefficient ring. We give the map on every representative.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra PrincipalParts Support Module TensorProduct
open scoped TensorProduct
variable {B D : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  {f h : MvPowerSeries Bool B} {I V : Type} [Fintype I] [LinearOrder I]
  [AddCommGroup V] [Module D V] (b : Basis I D V)
  {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B}
local notation "E" => Both Bool B
local notation "S" => MvPowerSeries Bool B
local notation "l" => first B Bool
local notation "Λ" n:max => (⋀[E]^n (I → E))
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1000000

abbrev Cohomology (d : (I → E) →ₗ[E] E) (f h : S) (n : ℕ) :=
  (window d n).Supported (l f) (l h) S

namespace SupportPair
variable [IsNoetherianRing B] (H : SupportPair f h) (hd : ∀ v, mu (d v) = 0)
include H hd

def comparison (n : ℕ) :
    Cohomology d f h n ≃ₗ[S] PrincipalParts.H f h ⊗[D] (⋀[D]^n V) := by
  letI := Module.compHom (↥(Λ n)) (algebraMap D S)
  letI := IsScalarTower.of_compHom D S (↥(Λ n))
  exact (H.all_degrees hd n).equiv (b.exteriorPower n) ((Pi.basisFun E I).exteriorPower n)

theorem comparison_value (n k : ℕ)
    (z : (window d n).cycles (l f ^ k) (l h ^ k)) :
    H.comparison b hd n ((window d n).into (l f) (l h) S k (Submodule.Quotient.mk z)) =
      readTop f h diagonalMap (b.exteriorPower n) ((Pi.basisFun E I).exteriorPower n)
        k z.val.2.2.2 :=
  (H.all_degrees hd n).value _ _ k z

end SupportPair
end PlaneDiagonal
end

noncomputable section
namespace PrincipalParts
open Module TensorProduct
open scoped TensorProduct
variable {A D V W : Type} [CommRing A] [CommRing D] [Algebra D A] [AddCommGroup V]
  [AddCommGroup W] [Module D V] [Module D W] (f h : A) (n : ℕ)

def onExterior (g : V →ₗ[D] W) :
    H f h ⊗[D] (⋀[D]^n V) →ₗ[A] H f h ⊗[D] (⋀[D]^n W) :=
  AlgebraTensorModule.map (LinearMap.id : H f h →ₗ[A] H f h) (exteriorPower.map n g)

theorem onExterior_tmul (g : V →ₗ[D] W) (a : H f h) (w : ⋀[D]^n V) :
    onExterior f h n g (a ⊗ₜ[D] w) = a ⊗ₜ[D] exteriorPower.map n g w := by
  rw [onExterior,AlgebraTensorModule.map_tmul,LinearMap.id_apply]

theorem onExterior_inj (g : V →ₗ[D] W) (r : W →ₗ[D] V) (hr : r.comp g = LinearMap.id) :
    Function.Injective (onExterior f h n g) := by
  refine Function.LeftInverse.injective (g := onExterior f h n r) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    rw [onExterior_tmul,onExterior_tmul,← LinearMap.comp_apply,← exteriorPower.map_comp,hr,
      exteriorPower.map_id,LinearMap.id_apply]
  | add z w hz hw => rw [map_add,map_add,hz,hw]

end PrincipalParts
end
