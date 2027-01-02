module

public import EnlargeFractions
public import AllDegreeComparison

/-!
Naturality under enlargement of support. On any representative the
induced map agrees with the change of both denominators in the augmented
complex, for every choice of valid exponents and matrix.
-/

@[expose] public section

noncomputable section
namespace Support
open Module TensorProduct PrincipalParts
open scoped TensorProduct
variable {A E : Type} [CommRing A] [CommRing E]
  {x y f h : A} {i j : ℕ}

def Change.send (e : Change (x^i) (y^i) (f^j) (h^j)) (u : A →+* E) :
    Change (u x ^ i) (u y ^ i) (u f ^ j) (u h ^ j) :=
  ⟨u e.a,u e.b,u e.c,u e.d,by simpa only [map_pow,map_mul,map_add] using congrArg u e.first,
    by simpa only [map_pow,map_mul,map_add] using congrArg u e.second⟩

theorem Change.det_send (e : Change (x^i) (y^i) (f^j) (h^j)) (u : A →+* E) :
    (e.send u).det = u e.det := by
  simp [send,det]

namespace Enlargement
variable {D V W : Type} [CommRing D] [Algebra D A] [AddCommGroup V] [Module D V]
  [AddCommGroup W] [Module D W] (U : Enlargement x y f h)

def tensor (V : Type) [AddCommGroup V] [Module D V] :
    H x y ⊗[D] V →ₗ[A] H f h ⊗[D] V :=
  AlgebraTensorModule.map U.fractions LinearMap.id

theorem tensor_apply (e : Change (x^i) (y^i) (f^j) (h^j)) (a : A) (v : V) :
    U.tensor V (atLevel x y i a ⊗ₜ[D] v) = atLevel f h j (e.det*a) ⊗ₜ[D] v := by
  rw [tensor,AlgebraTensorModule.map_tmul,U.value i j e,LinearMap.id_apply]

theorem exterior (n : ℕ) (g : V →ₗ[D] W) (z : H x y ⊗[D] (⋀[D]^n V)) :
    U.tensor _ (onExterior x y n g z) = onExterior f h n g (U.tensor _ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t v =>
    obtain ⟨k,a,rfl⟩ := represent x y t
    rw [onExterior_tmul,tensor_apply _ (U.matrix k),tensor_apply _ (U.matrix k),onExterior_tmul]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

variable [Algebra A E] {L J : Type} [AddCommGroup L] [Module E L] [Module A L]
  [IsScalarTower A E L] [Fintype J] (μ : E →ₐ[A] A) (b : Basis J D V) (c : Basis J E L)

theorem read (e : Change (x^i) (y^i) (f^j) (h^j)) (w : L) :
    U.tensor V (readTop x y μ b c i w) =
      readTop f h μ b c j ((e.send (algebraMap A E)).det • w) := by
  rw [Change.det_send,IsScalarTower.algebraMap_smul,map_smul,
    readTop_apply,readTop_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [U.tensor_apply e,smul_tmul',← map_smul,smul_eq_mul]

end Enlargement
end Support
end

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


namespace SupportPair
variable [IsNoetherianRing B] {x y : MvPowerSeries Bool B} (X : SupportPair x y)
  (F : SupportPair f h) (hd : ∀ v, mu (d v) = 0) (U : Enlargement x y f h)

def enlarge (n : ℕ) : Cohomology d x y n →ₗ[S] Cohomology d f h n :=
  (F.comparison b hd n).symm.toLinearMap.comp
    ((U.tensor (D:=D) (↥(⋀[D]^n V))).comp (X.comparison b hd n).toLinearMap)

theorem natural (n : ℕ) (z : Cohomology d x y n) :
    F.comparison b hd n (X.enlarge b F hd U n z) =
      U.tensor _ (X.comparison b hd n z) := by
  exact (F.comparison b hd n).apply_symm_apply _

theorem enlarge_value (n i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j))
    (z : (window d n).cycles (l x ^ i) (l y ^ i)) :
    X.enlarge b F hd U n ((window d n).into (l x) (l y) S i (Submodule.Quotient.mk z)) =
      (window d n).into (l f) (l h) S j
        (Submodule.Quotient.mk ((window d n).transition (e.send (l)) z)) := by
  apply (F.comparison b hd n).injective
  have hu := X.natural b F hd U n ((window d n).into (l x) (l y) S i (Submodule.Quotient.mk z))
  have hx := X.comparison_value b hd n i z
  have hy := F.comparison_value b hd n j ((window d n).transition (e.send (l)) z)
  have hv := U.read diagonalMap (b.exteriorPower n) ((Pi.basisFun E I).exteriorPower n)
    e z.val.2.2.2
  exact hu.trans ((congrArg (U.tensor (D:=D) (↥(⋀[D]^n V))) hx).trans (hv.trans hy.symm))

end SupportPair
end PlaneDiagonal
end
