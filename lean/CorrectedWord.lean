module

public import LineRank
public import GroupWords
public import ExteriorReading
public import FullControl

/-!
Correct a word to order k along a line without changing its
integral value under multiplication of the tensor factors.
The resulting discrepancy belongs to the actual line lattice.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open PlaneKoszul Module PrincipalParts
open scoped TensorProduct
variable {A E D W J : Type} [CommRing A] [CommRing E] [CommRing D]
    [Algebra D A] [Algebra A E] [Algebra D E] [IsScalarTower D A E]
    [AddCommGroup W] [Module D W] [Fintype J] [LinearOrder J]
    (x y : A) (μ : E →ₐ[A] A) (k : ℕ)
local notation "Q" => (J → E)
local notation "t" => Pi.basisFun E J

omit [LinearOrder J] in
theorem congruent_letters {u v : Q} (h : ∀ i, μ (u i) = μ (v i)) :
    Congruent x y μ k u v := by
  intro a
  conv => lhs; rw [← (t).sum_repr u]
  conv => rhs; rw [← (t).sum_repr v]
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,map_mul,h]

theorem wed_read (b : Basis J D W) (F : W →ₗ[D] Q) (hF : ∀ i, F (b i) = t i)
    (u v : Q) (a c : W)
    (hu : ∀ i, μ (u i) = μ (F a i)) (hv : ∀ i, μ (v i) = μ (F c i)) :
    readTop x y μ (b.exteriorPower 2) ((t).exteriorPower 2) k (wed E u v) =
      atLevel x y k 1 ⊗ₜ[D] wed D a c := by
  have he : Congruent x y μ k (wed E u v) (wed E (F a) (F c)) := by
    apply Congruent.exterior
    intro i
    fin_cases i
    · exact congruent_letters _ _ _ _ hu
    exact congruent_letters _ _ _ _ hv
  refine (he.read _ _).trans ?_
  rw [← readTop_lift x y μ (b.exteriorPower 2) ((t).exteriorPower 2)
    (KoszulExterior.extend (E:=E) 2 F) (extend_basis 2 b t F hF),wed,wed,extend_apply]
  congr 2

end KoszulExterior
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines RingBalance PlaneAlgebra SeriesLocal MvPowerSeries KoszulExterior PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis J ℤ G)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "L" => (PadicInt p ⊗[ℤ] G)
local notation "t" => Pi.basisFun T J
local notation "u" => Basis.constr (Basis.baseChange D b) D (Pi.basisFun T J)
local notation "a" => DiagonalRegular.ratio D (letters e) ∘ (Multiplicative.ofAdd ∘ b)
local notation "d" => form (a)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 430000

def discrepancy {α γ : G} {c : D} (h : e γ = c • e α) : V e :=
  ⟨1 ⊗ₜ[ℤ] γ - c • (1 ⊗ₜ[ℤ] α),LinearMap.mem_ker.mpr (by
    rw [map_sub,map_smul,evaluate_pure,evaluate_pure,h,sub_self])⟩

theorem discrepancy_on_line {α γ : G} {c : D} (h : e γ = c • e α) (l : Lines p)
    (ha : α ∈ U e l) (hb : γ ∈ U e l) : discrepancy e h ∈ W e l :=
  (liftLine e l).range.sub_mem (pure_line e l ⟨γ,hb⟩)
    ((liftLine e l).range.smul_mem c (pure_line e l ⟨α,ha⟩))

theorem word_lift (x : G) (i : J) : u ((1:D) ⊗ₜ[ℤ] x) i = (b.repr x i : T) := by
  classical
  conv => lhs; rw [← (b.baseChange D).sum_repr ((1:D) ⊗ₜ[ℤ] x)]
  simp only [map_sum,Basis.baseChange_repr_tmul,map_smul,Basis.constr_basis,
    Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.basisFun_apply,Pi.single_eq_same,zsmul_eq_mul,mul_one,
      ← IsScalarTower.algebraMap_smul T,smul_eq_mul,map_intCast,mul_one]
  · intro j _ h
    rw [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm h),smul_zero]
  simp

theorem corrected_word {α γ : G} {c : D} (h : e γ = c • e α)
    {f : A} (hf : f ∣ direction (e α)) (k : ℕ) :
    ∃ w : J → T, fl f ^ k ∣ d w ∧
      ∀ i, fullMap D (w i) = fullMap D (u (discrepancy e h).val i) := by
  obtain ⟨F,hF⟩ := words b D (letters e)
  obtain ⟨r,hr,hd⟩ := line_jet e c h f hf k
  have H (x : G) (i : J) : diag D (F x i) = diag D (u ((1:D) ⊗ₜ[ℤ] x) i) := by
    rw [word_lift,map_intCast]
    have hz := hF.diagonal (diag D) (fun z => diag_ratio (letters e) _) x
    exact (congrFun hz i).trans (coords_apply b x i)
  refine ⟨F γ - r • F α,?_,?_⟩
  · change fl f ^ k ∣ form (SeriesLocal.diff D (letters e) ∘ b) (F γ - r • F α)
    rw [map_sub,map_smul,hF.eval,hF.eval,smul_eq_mul]
    exact hd
  intro i
  change diag D (F γ i - r * F α i) =
    diag D (u ((1:D) ⊗ₜ[ℤ] γ - c • (1 ⊗ₜ[ℤ] α)) i)
  rw [map_sub,map_mul,hr,H,H,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
    ← IsScalarTower.algebraMap_smul T,smul_eq_mul,map_sub,map_mul]
  have hC : diag D (algebraMap D T c) = C c := (fullMap D).commutes (C c)
  rw [hC]

end PlaneDiagonal
end
