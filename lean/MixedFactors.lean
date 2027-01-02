module

public import ExplicitModule
public import FiniteInvariant
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
Mixed orders as modules, both for the finite invariant and for the
left action of the series ring on the whole torsion subgroup.
-/

@[expose] public section
noncomputable section
namespace PlaneTorsion
open TensorProduct
variable {p : ℕ} [Fact p.Prime] {M F : Type} [AddCommGroup M] [AddCommGroup F]
    [Module (PadicInt p) M] [Module (PadicInt p) F]
local notation "D" => PadicInt p

theorem scalar_factor {k : ℕ} (x : M) (h : (p^k : ℕ) • x = 0) (r : D) :
    r • x = (PadicInt.toZModPow k r).val • x := by
  let z := PadicInt.toZModPow k r
  have he : r - (↑z.val : D) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at he
  obtain ⟨b,hb⟩ := he
  rw [← Nat.cast_smul_eq_nsmul D,← sub_eq_zero,← sub_smul,hb,mul_comm,
    mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,h,smul_zero]

/-- Any additive identification of the p-primary group is linear
for its given p-adic scalar action. -/
def linearFactors (e : M ≃+ tor D F) : M ≃ₗ[D] tor D F :=
  e.toLinearEquiv fun r x => by
    obtain ⟨k,hk⟩ := (p_primary (e x).val).mp (e x).property
    have hy : (p^k : ℕ) • e x = 0 := by
      apply Subtype.ext
      change (p^k : ℕ) • (e x).val = 0
      rwa [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow]
    have hx : (p^k : ℕ) • x = 0 := e.injective (by rw [map_nsmul,hy,map_zero])
    rw [scalar_factor x hx r,map_nsmul,scalar_factor (e x) hy r]

def residueFactor (p k : ℕ) [Fact p.Prime] : Factor p k ≃+ ZMod (p^k) :=
  ((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p:=p) k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=PadicInt.toZModPow k)
      (fun z => ⟨↑z.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩))).toAddEquiv

open PrincipalParts
local notation "S" => MvPowerSeries Bool D
local notation "H" => Plane D

def principalFactors {I : Type} [Fintype I] (k : I → ℕ) (e : (∀ i, Factor p (k i)) ≃ₗ[D] F) :
    (∀ i, H ⧸ multiples p (k i)) ≃ₗ[S] H ⊗[D] F := by
  classical
  let f := LinearEquiv.piCongrRight (fun i => cyclic_equiv (residueFactor p (k i)).symm)
  let g := piRight D S H (fun i => Factor p (k i))
  exact (f.trans g.symm).trans (AlgebraTensorModule.congr (LinearEquiv.refl S H) e)

end PlaneTorsion
end

noncomputable section
namespace PowerPlane
open AllOrders PlaneAlgebra PlaneDiagonal PlaneTorsion AxisWedges

variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (a : Fin n → ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool D
local notation "H" => PrincipalParts.Plane D
local notation "Γ" => group t a
local notation "u" => embed t a
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 380000

def pairOrder (i : Pairs n) : ℕ := min (a i.val.1) (a i.val.2)

theorem integral_factors (h : Independent t n) :
    Nonempty ((∀ i, Factor p (pairOrder a i)) ≃ₗ[D] tor D (invariant u)) := by
  let e := AddEquiv.piCongrRight (fun i => residueFactor p (pairOrder a i))
  let f : Factors p a ≃+ tor D (invariant u) := Classical.choice (finite_factors t a h)
  exact ⟨linearFactors (e.trans f)⟩

/-- The full left-module formula for different exponents, including
trivial factors and the empty product. -/
theorem module_orders (h : Independent t n) :
    let _ := RingHom.toAlgebra (R:=S) («S»:=M Γ) (ringL Γ)
    Nonempty ((∀ i, H ⧸ PrincipalParts.multiples p (pairOrder a i)) ≃ₗ[S] tor S (M Γ)) := by
  let _ := RingHom.toAlgebra (R:=S) («S»:=M Γ) (ringL Γ)
  have hf := given_axes u (basis n) (embed_injective t a h) (axes t a)
  dsimp only [TorsionFormula] at hf
  let e := Classical.choice (integral_factors t a h)
  exact ⟨(principalFactors (pairOrder a) e).trans (Classical.choice hf)⟩

end PowerPlane
end
