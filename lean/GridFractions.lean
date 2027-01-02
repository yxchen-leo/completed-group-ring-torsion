module

public import GridEntries

/-!
Read rectangular principal parts in the comparison, including unequal
denominators. The change-of-denominators determinant is the monomial
that selects the required coefficient at a common square level.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open PlaneDiagonal PlaneAlgebra SeriesLocal PlaneKoszul PlaneTensor
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (k : ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
local notation "u" => embed t (same k)
local notation "b" => basis 2
local notation "x" => (MvPowerSeries.X false : S)
local notation "y" => (MvPowerSeries.X true : S)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 460000

open PrincipalParts

theorem lift_column (i : Tail 2) :
    vec («E»:=E) (Pi.basisFun D (Tail 2) i) = Pi.basisFun E (Tail 2) i := by
  funext l
  simp only [vec,LinearMap.compLeft_apply,Function.comp_apply,Algebra.linearMap_apply,
    Pi.basisFun_apply,Pi.single_apply]
  split <;> simp only [map_zero,map_one]

theorem read_oriented [LinearOrder (Tail 2)] (n : ℕ) :
    symbol n (oriented t k) = atLevel x y n 1 ⊗ₜ[D] vector p k := by
  rw [← symbol_lift]
  simp only [oriented,vector,primitiveTop,Hcol,Zcol,horizontalRow,mixedRow,
    ← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_add,map_sub,map_nsmul,
    exterior_wedge,lift_column,wed_smul,wed_smul']
  simp only [symbol_scale,vertical_diagonal,one_smul]

def fraction (p : ℕ) [Fact p.Prime] (i j : ℕ) : PrincipalParts.Plane (PadicInt p) :=
  expansion.symm (Finsupp.single (i,j) 1)

theorem read_rectangle (i j n : ℕ) (hi : i < n) (hj : j < n) :
    atLevel x y n (x^(n-(i+1)) * y^(n-(j+1))) = fraction p i j := by
  apply expansion.injective
  rw [fraction,LinearEquiv.apply_symm_apply,expansion_at,MvPowerSeries.X_pow_eq,
    MvPowerSeries.X_pow_eq,MvPowerSeries.monomial_mul_monomial,one_mul]
  exact rect_single n (i,j) ⟨hi,hj⟩ 1

theorem grid_face (i j : ℕ) :
    psi (tail_diagonal u b) (fraction p i j ⊗ₜ[D] vector p k) =
      (gridForm t k).range.mkQ (T t k (i+1) (j+1)) := by
  let : LinearOrder (Tail 2) := LinearOrder.lift' (Fintype.equivFin (Tail 2))
    (Fintype.equivFin (Tail 2)).injective
  let n := (i+1) + (j+1)
  have hi : i+1 ≤ n := Nat.le_add_right _ _
  have hj : j+1 ≤ n := Nat.le_add_left _ _
  let r := n-(i+1)
  let s := n-(j+1)
  have hx : r+(i+1) = n := Nat.sub_add_cancel hi
  have hy : s+(j+1) = n := Nat.sub_add_cancel hj
  obtain ⟨a,c,hc⟩ := grid_lift t k (i+1) (j+1)
  have hc' := (low (gridForm t k)).change
    (Support.Change.scale _ _ (parameter p false ^ r) (parameter p true ^ s)) hc
  rw [Support.Change.det_scale] at hc'
  dsimp only [Support.Change.scale] at hc'
  rw [← pow_add,← pow_add,hx,hy] at hc'
  have hz := psi_value (tail_diagonal u b) n hc'
  rw [symbol_scale,read_oriented,map_mul,map_pow,map_pow,parameter,parameter,
    mu_left,mu_left,TensorProduct.smul_tmul',← map_smul,smul_eq_mul,mul_one,
    read_rectangle i j n hi hj] at hz
  exact hz

theorem prescribed_grid (h : Independent t 2) :
    ∃ f : (H ⧸ multiples p k) ≃ₗ[S] PlaneTorsion.tor S (E ⧸ (gridForm t k).range),
    ∀ i j, (f ((multiples p k).mkQ (fraction p i j))).val =
      (gridForm t k).range.mkQ (T t k (i+1) (j+1)) := by
  have hv := prescribed_vector t k h
  exact ⟨hv.choose,fun i j => (hv.choose_spec _).trans (grid_face t k i j)⟩

end PowerPlane
end
