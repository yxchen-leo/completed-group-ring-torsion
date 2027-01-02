module

public import ReadTop
public import PlaneFractions
public import KoszulStage

/-!
Degree zero with support for the Koszul complex after the two coordinate
relations. Every tensor has a finite supported representative. The zero
criterion is exactly the augmented boundary condition, and equality can be
tested at a common level. The map to the ordinary quotient is series-linear.
The identity at the diagonal is the only constraint on the remaining entries.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra PrincipalParts PlaneTensor MvPowerSeries Module TensorProduct
open scoped TensorProduct
variable {B : Type} [CommRing B] {I : Type} [Fintype I]
local notation "S" => MvPowerSeries Bool B
local notation "X₁" => (X false : S)
local notation "X₂" => (X true : S)
local notation "E" => Both Bool B
local notation "l" => first B Bool
local notation "W" => ⋀[B]^2 (I → B)
local notation "L" => ⋀[E]^2 (I → E)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 84000
set_option maxHeartbeats 850000

def diagonalMap : E →ₐ[S] S where
  __ := mu
  commutes' := mu_left

variable [IsNoetherianRing B]
  {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B} (hd : ∀ u, mu (d u) = 0)
local notation "M" => (E ⧸ d.range)
local notation "F" => PrincipalParts.Plane B ⊗[B] W

def level (n : ℕ) : W →ₗ[B] M :=
  ((evalBox hd n).restrictScalars B).comp exterior

theorem levels : Compatible X₁ X₂ (level hd) := by
  constructor
  · intro n k v
    have h := grows hd n k (exterior v)
    rw [map_smul,show l ((X₁*X₂)^k) = algebraMap S E ((X₁*X₂)^k) by rfl,
      IsScalarTower.algebraMap_smul] at h
    exact h
  intro n a ha v
  have hz := on_scalar hd n ((Support.multiple_ideal _).mp ha) (exterior v)
  rw [map_smul,show l a = algebraMap S E a by rfl,IsScalarTower.algebraMap_smul] at hz
  exact hz

def psi : F →ₗ[S] M := (levels hd).assemble

theorem psi_at (n : ℕ) (a : S) (v : W) :
    psi hd (atLevel X₁ X₂ n a ⊗ₜ[B] v) = a • evalBox hd n (exterior v) :=
  (levels hd).on_tmul n a v

section Coordinates
variable [LinearOrder I]
local notation "b₀" => (Basis.exteriorPower 2 (Pi.basisFun B I))
local notation "b₁" => (Basis.exteriorPower 2 (Pi.basisFun E I))

def symbol (n : ℕ) : L →ₗ[S] F := readTop X₁ X₂ diagonalMap b₀ b₁ n

omit [IsNoetherianRing B] in
theorem symbol_kernel (n : ℕ) (w : L) :
    symbol n w = 0 ↔ w ∈ Support.multiples L (l X₁ ^ n) (l X₂ ^ n) := by
  refine readTop_kernel X₁ X₂ diagonalMap b₀ b₁ n ?_ w
  intro t
  rw [level_zero,Support.multiple_ideal]
  exact (contraction n n t).symm

omit [IsNoetherianRing B] in
theorem symbol_enlarge (n k : ℕ) (w : L) :
    symbol (n+k) ((X₁*X₂)^k • w) = symbol n w :=
  readTop_grows X₁ X₂ diagonalMap b₀ b₁ n k w

omit [IsNoetherianRing B] in
theorem symbol_lift (n : ℕ) (v : W) :
    symbol n (exterior («E»:=E) v) = atLevel X₁ X₂ n 1 ⊗ₜ[B] v :=
  readTop_lift X₁ X₂ diagonalMap b₀ b₁ exterior exterior_basis n v

omit [IsNoetherianRing B] in
theorem all_symbols (z : F) : ∃ n w, z = symbol n w :=
  readTop_surj X₁ X₂ diagonalMap b₀ b₁ exterior exterior_basis z

theorem psi_symbol (n : ℕ) (w : L) :
    psi hd (symbol n w) = evalBox hd n w := by
  refine readTop_commute X₁ X₂ diagonalMap b₀ b₁ (evalBox hd n) (psi hd) n ?_ ?_ w
  · intro t v
    rw [on_diagonal hd n t v,map_smul,
      show l (mu t) = algebraMap S E (mu t) by rfl,IsScalarTower.algebraMap_smul]
    rfl
  intro j
  rw [psi_at,one_smul,exterior_basis]

theorem psi_zero (n : ℕ) (w : L) :
    psi hd (symbol n w) = 0 ↔
      ∃ u v, (PlaneKoszul.low d).Cycle (l X₁ ^ n) (l X₂ ^ n) 0 u v w := by
  rw [psi_symbol]
  exact (planeStage hd n n).kernel w

theorem psi_value (n : ℕ) {w : L} {u v : I → E} {t : E}
    (h : (PlaneKoszul.low d).Cycle (l X₁ ^ n) (l X₂ ^ n) t u v w) :
    psi hd (symbol n w) = d.range.mkQ t := by
  rw [psi_symbol]
  exact (planeStage hd n n).value h


include hd in
theorem represented (z : F) : ∃ (n : ℕ) (t : E) (u v : I → E) (w : L),
    (PlaneKoszul.low d).Cycle (l X₁ ^ n) (l X₂ ^ n) t u v w ∧ z = symbol n w := by
  obtain ⟨n,w,rfl⟩ := all_symbols z
  obtain ⟨u,v,t,h⟩ := (planeStage hd n n).lift w
  exact ⟨n,t,u,v,w,h,rfl⟩

include hd in
theorem symbol_zero (n : ℕ) {w : L} {u v : I → E} {t : E}
    (h : (PlaneKoszul.low d).Cycle (l X₁ ^ n) (l X₂ ^ n) t u v w) :
    symbol n w = 0 ↔
      (PlaneKoszul.low d).Boundary (l X₁ ^ n) (l X₂ ^ n) t u v w := by
  have s := planeStage hd n n
  rw [symbol_kernel,(PlaneKoszul.low d).boundary_iff _ _ s.regular s.syzygy h,
    PlaneKoszul.thin (thin_d hd n n)]

omit [IsNoetherianRing B] in
theorem same_symbol (n m : ℕ) (w z : L) :
    symbol n w = symbol m z ↔
      (X₁*X₂)^m • w - (X₁*X₂)^n • z ∈
        Support.multiples L (l X₁ ^ (n+m)) (l X₂ ^ (n+m)) := by
  rw [← symbol_kernel, map_sub, symbol_enlarge,Nat.add_comm n m,symbol_enlarge,sub_eq_zero]

theorem support_exact (z : M) : z ∈ (psi hd).range ↔
    ∃ n : ℕ, (PlaneKoszul.low d).restriction (l X₁ ^ n) (l X₂ ^ n) z = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨n,w,rfl⟩ := all_symbols a
    rw [psi_symbol]
    refine ⟨n,?_⟩
    apply LinearMap.mem_ker.mp
    rw [← (planeStage hd n n).exact_at_tensor]
    exact ⟨w,rfl⟩
  rintro ⟨n,h⟩
  have hh := LinearMap.mem_ker.mpr h
  rw [← (planeStage hd n n).exact_at_tensor] at hh
  obtain ⟨w,hw⟩ := hh
  exact ⟨_,(psi_symbol hd n w).trans hw⟩

end Coordinates
end PlaneDiagonal
end
