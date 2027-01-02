module

public import ThickDiagonal
public import KoszulLow
public import PolynomialTensor

/-!
Finite support for the polynomially balanced tensor. All generator ratios have
zero diagonal, including in positive characteristic. Read the exterior class from
the last component of the augmented cycle. The determinant transition implements
the usual change of denominator.
-/

@[expose] public section

noncomputable section
namespace Support.Change

variable {R : Type} [CommRing R]

def powers (x y : R) (n k : ℕ) : Change (x^n) (y^n) (x^(n+k)) (y^(n+k)) :=
  ⟨x^k,0,0,y^k, by rw [pow_add,mul_comm,zero_mul,add_zero],
    by rw [pow_add,mul_comm,zero_mul,zero_add]⟩

theorem det_powers (x y : R) (n k : ℕ) : (powers x y n k).det = (x*y)^k := by
  simp [powers,det,mul_pow]

end Support.Change

namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra Support PlaneKoszul
variable {B : Type} [CommRing B]
local notation "S" => MvPowerSeries Bool B
local notation "E" => Both Bool B
local notation "X₁" => (X false : S)
local notation "X₂" => (X true : S)
local notation "l" => first B Bool

variable {P : Type} [AddCommGroup P] [Module (Both Bool B) P] {d : P →ₗ[Both Bool B] Both Bool B}
local notation "L" => ⋀[E]^2 P

theorem thin_d (hd : ∀ u, mu (d u) = 0) (m n : ℕ) (u : P) :
    d u ∈ multiples E (l X₁ ^ m) (l X₂ ^ n) := by
  apply (multiple_ideal _).mpr
  apply (contraction m n _).mpr
  rw [hd]
  exact Submodule.zero_mem _

section
variable [IsNoetherianRing B] [Module.Free (Both Bool B) P] [Module.Finite (Both Bool B) P]

theorem planeStage (hd : ∀ u, mu (d u) = 0) (m n : ℕ) :
    (low d).Stage (l X₁ ^ m) (l X₂ ^ n) := by
  obtain ⟨hx,ht⟩ := regular_iff.mp (both_regular (B:=B) (show false ≠ true by decide) m n)
  exact ⟨hx,ht,middle_free P ht,cover (thin_d hd m n)⟩

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 800000

def atBox (hd : ∀ u, mu (d u) = 0) (m n : ℕ) :
    (low d).H (l X₁ ^ m) (l X₂ ^ n) ≃ₗ[E]
    (L ⧸ multiples L (l X₁ ^ m) (l X₂ ^ n)) :=
  let s := planeStage hd m n
  comparison s.regular s.middle s.syzygy (thin_d hd m n)

def evalBox (hd : ∀ u, mu (d u) = 0) (n : ℕ) : L →ₗ[E] (E ⧸ d.range) :=
  (planeStage hd n n).psi

theorem grows (hd : ∀ u, mu (d u) = 0) (n k : ℕ) (w : L) :
    evalBox hd (n+k) (l ((X₁*X₂)^k) • w) = evalBox hd n w := by
  have h := (planeStage hd n n).transition_value (Change.powers (l X₁) (l X₂) n k)
    (planeStage hd (n+k) (n+k)) w
  rw [Change.det_powers] at h
  rw [map_pow,map_mul]
  exact h

theorem on_box (hd : ∀ u, mu (d u) = 0) (n : ℕ) {w : L}
    (hw : w ∈ multiples L (l X₁ ^ n) (l X₂ ^ n)) :
    evalBox hd n w = 0 := by
  apply (planeStage hd n n).thick_zero
  rwa [thin (thin_d hd n n)]

theorem on_scalar (hd : ∀ u, mu (d u) = 0) (n : ℕ) {φ : S} (h : φ ∈ box n n) (w : L) :
    evalBox hd n (l φ • w) = 0 :=
  on_box hd n (from_coeff ((multiple_ideal _).mpr (lift_box h).1) w)

theorem on_diagonal (hd : ∀ u, mu (d u) = 0) (n : ℕ) (t : E) (w : L) :
    evalBox hd n (t • w) = evalBox hd n (l (mu t) • w) := by
  rw [← sub_eq_zero,← map_sub,← sub_smul t (l (mu t)) w]
  exact on_box hd n (from_coeff ((multiple_ideal _).mpr (diagonal n n t)) w)

end

variable {G I : Type} [Group G] [Fintype I] (χ : G →* MvPowerSeries Bool B) (g : I → G)

def system : (I → E) →ₗ[E] E := Fintype.linearCombination E (fun i => diff χ (g i))

theorem diagonal_diff (a : G) : mu (diff χ a) = 0 := by
  rw [diff,map_sub,map_mul,mu_left,mu_right,map_one,← map_mul,mul_inv_cancel,map_one,sub_self]

theorem diagonal_system (v : I → E) : mu (system χ g v) = 0 := by
  rw [system,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [smul_eq_mul,map_mul,diagonal_diff,mul_zero])

theorem system_range : (system χ g).range = equations χ (Set.range g) := by
  rw [system,Fintype.range_linearCombination,equations,← Set.range_comp]
  rfl

def toModel : (E ⧸ (system χ g).range) ≃ₗ[E] Model χ (Set.range g) :=
  Submodule.quotEquivOfEq _ _ (system_range χ g)

end PlaneDiagonal
end
