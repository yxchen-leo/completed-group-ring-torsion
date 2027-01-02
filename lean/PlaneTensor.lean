module

public import DoubleFractions
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
Scalar extension on exterior squares and the linear universal property for a
family of compatible supported classes. The assembled map is linear for the
whole series ring, not only for its ring of coefficients.
-/

@[expose] public section

noncomputable section
namespace PlaneTensor
open PrincipalParts Module
open scoped TensorProduct
variable {B : Type} [CommRing B] {I : Type}
local notation "W" => ⋀[B]^2 (I → B)

section Extension
variable {T : Type} [CommRing T] [Algebra B T] {V P : Type}
  [AddCommGroup V] [Module B V] [AddCommGroup P] [Module T P] [Module B P]
  [IsScalarTower B T P]

def restrictAlt (T : Type) [CommRing T] {Q : Type} [AddCommGroup Q] [Module T Q] [Module B Q]
    [Algebra B T] [IsScalarTower B T Q] : Q [⋀^Fin 2]→ₗ[B] (⋀[T]^2 Q) :=
  ⟨(exteriorPower.ιMulti T 2).toMultilinearMap.restrictScalars B,
    fun v _ _ he hij => (exteriorPower.ιMulti T 2).map_eq_zero_of_eq v he hij⟩

def ext2 (u : V →ₗ[B] P) : (⋀[B]^2 V) →ₗ[B] (⋀[T]^2 P) :=
  exteriorPower.alternatingMapLinearEquiv ((restrictAlt T).compLinearMap u)

theorem ext2_apply (u : V →ₗ[B] P) (v : Fin 2 → V) :
    ext2 (T:=T) u (exteriorPower.ιMulti B 2 v) = exteriorPower.ιMulti T 2 (u ∘ v) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem ext2_wed (u : V →ₗ[B] P) (v w : V) :
    ext2 (T:=T) u (PlaneKoszul.wed B v w) = PlaneKoszul.wed T (u v) (u w) := by
  rw [PlaneKoszul.wed,PlaneKoszul.wed,ext2_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

end Extension

section Algebra
variable {E : Type} [CommRing E] [Algebra B E]
local notation "L" => ⋀[E]^2 (I → E)

def vec : (I → B) →ₗ[B] I → E := (Algebra.linearMap B E).compLeft I

def exterior : W →ₗ[B] L := ext2 (T:=E) vec

theorem exterior_wedge (u v : I → B) : exterior (E:=E) (PlaneKoszul.wed B u v) =
    PlaneKoszul.wed E (vec (E:=E) u) (vec (E:=E) v) := by
  unfold exterior
  rw [ext2_wed]

theorem exterior_basis [Fintype I] [LinearOrder I] (j : Set.powersetCard I 2) :
    exterior ((Pi.basisFun B I).exteriorPower 2 j) =
    (Pi.basisFun E I).exteriorPower 2 j := by
  rw [exteriorPower.basis_apply,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMulti_family,exterior,ext2_apply]
  congr 1
  funext i k
  simp only [Function.comp_apply,vec,LinearMap.compLeft_apply,Algebra.linearMap_apply,
    Pi.basisFun_apply,Pi.single_apply]
  split <;> simp only [map_zero,map_one]

end Algebra

section Assembly

variable {A M V : Type} [CommRing A] [Algebra B A]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower B A M]
  [AddCommGroup V] [Module B V] {x y : A}

structure Compatible (x y : A) (f : ℕ → V →ₗ[B] M) : Prop where
  grow : ∀ n k v, (x*y)^k • f (n+k) v = f n v
  kill : ∀ n a, a ∈ Support.multiples A (x^n) (y^n) → ∀ v, a • f n v = 0

namespace Compatible
variable {f : ℕ → V →ₗ[B] M} (hf : Compatible x y f)

def stages : System x y (V →ₗ[B] M) where
  f n := { toFun := fun a => a • f n
           map_zero' := zero_smul _ _
           map_add' a b := add_smul a b _ }
  grow n k a := by
    apply LinearMap.ext
    intro v
    change ((x*y)^k*a) • f (n+k) v = a • f n v
    rw [mul_comm _ a,mul_smul,hf.grow]
  vanish n a ha := LinearMap.ext (hf.kill n a ha)

def bilinear : H x y →ₗ[A] V →ₗ[B] M :=
  hf.stages.lift (fun n r a => mul_smul r a (f n))

def assemble : H x y ⊗[B] V →ₗ[A] M :=
  TensorProduct.AlgebraTensorModule.lift hf.bilinear

theorem on_tmul (n : ℕ) (a : A) (v : V) :
    hf.assemble (atLevel x y n a ⊗ₜ[B] v) = a • f n v := by
  rw [assemble,TensorProduct.AlgebraTensorModule.lift_tmul]
  exact DFunLike.congr_fun (hf.stages.value_at n a) v

end Compatible
end Assembly
end PlaneTensor
end
