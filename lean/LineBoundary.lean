module

public import CorrectedWord
public import DiagonalBoundary
public import FullPrecision

/-!
An integral lift of a line contribution directly on the larger
support. Its connecting image is the diagonal fraction tensored with
the wedge of the two discrepancies, including nonprimitive lines.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneKoszul Support
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
  (d : P →ₗ[R] R) {x y : R} {k : ℕ}

theorem punctured_pair {u v : P} (hu : x^k ∣ d u) (hv : x^k ∣ d v) (a : R) :
    ∃ z : (low d).near x y 0 k, z.val.1 = 0 ∧ z.val.2.2 = a • wed R u v := by
  obtain ⟨w,hw,hd⟩ := divided_wedge d hu hv
  refine ⟨⟨(0,a • w,a • wed R u v),?_⟩,rfl,rfl⟩
  rw [Low.near_zero]
  change d 0 = _ ∧ d (a • w) = _ ∧ differential d (a • wed R u v) = _
  simp only [map_zero,map_smul,hw,hd,smul_zero,sub_zero,smul_comm (x^k) a,and_self]

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines RingBalance PlaneAlgebra SeriesLocal MvPowerSeries KoszulExterior PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J] [LinearOrder J]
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

open PrincipalParts
local notation "K" => low (d)
local notation "B" => Basis.baseChange D b
variable {α γ γ' : G} {c c' : PadicInt p} {f h : MvPowerSeries Bool (PadicInt p)}

theorem corrected_top (hc : e γ = c • e α) (hc' : e γ' = c' • e α)
    (hf : f ∣ direction (e α)) (k : ℕ) (r : T) :
    ∃ z : (K).near (fl f) (fl h) 0 k, z.val.1 = 0 ∧
      readTop f h (fullMap D) ((B).exteriorPower 2) ((t).exteriorPower 2) k z.val.2.2 =
        onExterior f h 2 (V e).subtype
          (atLevel f h k (diag D r) ⊗ₜ[D] wed D (discrepancy e hc) (discrepancy e hc')) := by
  have h₁ := corrected_word e b hc hf k
  have h₂ := corrected_word e b hc' hf k
  let v := h₁.choose
  let w := h₂.choose
  have av := h₁.choose_spec.2
  have aw := h₂.choose_spec.2
  have h₃ := punctured_pair (x:=fl f) (y:=fl h) (k:=k) (d) h₁.choose_spec.1 h₂.choose_spec.1 r
  let z := h₃.choose
  have hz := h₃.choose_spec.1
  have he := h₃.choose_spec.2
  have ha (i) : u ((B) i) = t i := Basis.constr_basis _ _ _ i
  have hr := wed_read f h (fullMap D) k (B) u ha v w (discrepancy e hc).val
    (discrepancy e hc').val av aw
  refine ⟨z,hz,?_⟩
  rw [he,readTop_scale,hr,onExterior_tmul,PlaneLines.map_pair,TensorProduct.smul_tmul',
    ← map_smul,smul_eq_mul,mul_one]
  rfl

theorem line_delta (Y : FullComparison.Coordinates (B) (V e).subtype (d) f h)
    (hg : ∃ r : L →ₗ[D] (V e), r.comp (V e).subtype = LinearMap.id)
    (hc : e γ = c • e α) (hc' : e γ' = c' • e α)
    (hf : f ∣ direction (e α)) (k : ℕ) (r : T) :
    ∃ z : (K).near (fl f) (fl h) 0 k, z.val.1 = 0 ∧
      Y.delta ((K).oneAt (fl f) (fl h) 0 k (Submodule.Quotient.mk z)) =
        atLevel f h k (diag D r) ⊗ₜ[D] wed D (discrepancy e hc) (discrepancy e hc') := by
  have hz := corrected_top e b (h:=h) hc hc' hf k r
  refine ⟨hz.choose,hz.choose_spec.1,?_⟩
  have hi := onExterior_inj (V:=↥(V e)) (W:=(D ⊗[ℤ] G)) f h 2 (V e).subtype hg.choose hg.choose_spec
  exact hi ((Y.delta_at k hz.choose).trans hz.choose_spec.2)

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines PrincipalParts PlaneKoszul RingBalance SeriesLocal DiagonalRegular
open scoped TensorProduct
attribute [local instance] axesOrder
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
  {α β γ γ' : G} {c c' : PadicInt p}
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "T" => Full D
local notation "d" => form (ratio D (letters e) ∘ Multiplicative.ofAdd ∘ b)
local notation "x" => direction (e α)
local notation "y" => direction (e β)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 820000

include hb in
theorem integral_line_delta (hne : area (e α) (e β) ≠ 0)
    (hc : e γ = c • e α) (hc' : e γ' = c' • e α) (k : ℕ) (r : T) :
    ∃ Y : FullComparison.Coordinates (b.baseChange D) (V e).subtype (d) x y,
      ∃ z : (low d).near (fl x) (fl y) 0 k, z.val.1 = 0 ∧
        Y.delta ((low d).oneAt (fl x) (fl y) 0 k (Submodule.Quotient.mk z)) =
          atLevel x y k (diag D r) ⊗ₜ[D] wed D (discrepancy e hc) (discrepancy e hc') := by
  have h₀ := lattice_split e b hb
  let Y := (integral_full e b hb hne 2).coordinates h₀ (character_pair hne)
  exact ⟨Y,line_delta e b Y h₀ hc hc' dvd_rfl k r⟩

end PlaneDiagonal
end
