module

public import OpenBoundary
public import ExactSupport
public import SupportBridge

/-!
Compute the image of the connecting homomorphism before and
after coefficient reduction. The current signs send a punctured
cycle to its overlap component. The coefficient action factors
through the diagonal.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q F : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  [AddCommGroup F] [Module R F] (K : Low R T P L Q) (x y q : R)
local notation "N" => LinearMap.range (lsmul R F q)

def BoundaryImage (s : ℕ → L → F) (M : Set F) : Prop :=
  ∃ δ : K.OpenOne x y q →ₗ[R] (F ⧸ N),
    (∀ (i : ℕ) (z : K.near x y q i),
      δ (K.oneAt x y q i (Submodule.Quotient.mk z)) = (N).mkQ (s i z.val.2.2)) ∧
    ∀ z, z ∈ δ.range ↔ ∃ t ∈ M, (N).mkQ t = z

theorem identify_boundary (s : ℕ → L →ₗ[R] F) (H : K.Reading x y s) (M : Set F)
    (hs : Function.Surjective (K.openReduce x y q))
    (onto : ∀ z, ∃ i w, z = s i w)
    (he : ∀ i w, s i w ∈ M ↔ ∃ u v, K.Cycle (x^i) (y^i) 0 u v w) :
    K.BoundaryImage x y q (fun i => s i) M := by
  refine ⟨H.delta q,H.value q,fun z => ?_⟩
  rw [H.image q hs z]
  constructor
  · rintro ⟨i,u,v,w,h,rfl⟩
    exact ⟨_,(he i w).mpr ⟨u,v,h⟩,rfl⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨i,w,rfl⟩ := onto t
  obtain ⟨u,v,h⟩ := (he i w).mp ht
  exact ⟨i,u,v,w,h,rfl⟩

end Support.Low
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra PlaneTorsion PlaneKoszul Support
open scoped TensorProduct
variable {B I : Type} [CommRing B] [Fintype I] [LinearOrder I]
local notation "S" => MvPowerSeries Bool B
local notation "E" => Both Bool B
local notation "W" => ⋀[B]^2 (I → B)
local notation "L" => ⋀[E]^2 (I → E)
local notation "F" => PrincipalParts.Plane B ⊗[B] W
local notation "x" => first B Bool (X false)
local notation "y" => first B Bool (X true)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

abbrev diagonalAction : Module E F := Module.compHom (F) mu
attribute [local instance] diagonalAction

def reader (i : ℕ) : L →ₗ[E] F where
  __ := (symbol i).toAddHom
  map_smul' t w := symbol_scale i t w

variable [IsNoetherianRing B]
  {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B} (hd : ∀ v, mu (d v) = 0)
include hd

omit [IsNoetherianRing B] in
theorem reading : (low d).Reading x y reader := by
  constructor
  · intro i w hw
    rw [PlaneKoszul.thin (thin_d hd i i)] at hw
    exact (symbol_kernel i _).mpr hw
  intro i k w
  change symbol (i+k) ((x*y)^k • w) = symbol i w
  rw [symbol_scale,map_pow,map_mul,mu_left,mu_left,← map_smul,symbol_enlarge]

theorem connecting_image (C : Submodule B W) (he : ExactSupport C (psi hd)) (q : E)
    (hs : Function.Surjective ((low d).openReduce x y q)) :
    (low d).BoundaryImage x y q (fun i => symbol i) {z | z ∈ (push (B:=B) (U:=↥W) (V:=↥C) C.subtype).range} := by
  apply (low d).identify_boundary x y q reader (reading hd) _ hs all_symbols
  intro i w
  change symbol i w ∈ (push (B:=B) (U:=↥W) (V:=↥C) C.subtype).range ↔ _
  rw [← he.kernel,LinearMap.mem_ker,psi_zero]

end PlaneDiagonal
end
