module

public import LowCoordinates
public import FullPrecision
public import FullPunctured
public import CutRead

/-!
Identify the full supported group at the origin with principal
parts on the kernel lattice. Every element has a finite augmented
representative, whose tail projection is computed explicitly.
-/

@[expose] public section

noncomputable section
namespace PrincipalParts
open Module
open scoped TensorProduct
variable {A D V W U : Type} [CommRing A] [CommRing D] [Algebra D A]
  [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] [AddCommGroup U] [Module D U]
  (x y : A) (n : ℕ)

theorem onExterior_comp (f : V →ₗ[D] W) (g : W →ₗ[D] U) (z : H x y ⊗[D] (⋀[D]^n V)) :
    onExterior x y n g (onExterior x y n f z) = onExterior x y n (g.comp f) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    rw [onExterior_tmul,onExterior_tmul,onExterior_tmul,exteriorPower.map_comp,
      LinearMap.comp_apply]
  | add z w hz hw => rw [map_add,map_add,map_add,hz,hw]
end PrincipalParts

namespace PlaneTorsion
open PrincipalParts Module
open scoped TensorProduct
variable {B V W M : Type} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module B W] [AddCommGroup M] [Module (MvPowerSeries Bool B) M]
local notation "A" => MvPowerSeries Bool B
local notation "H" => PrincipalParts.Plane B

theorem ExactSupport.pull {C : Submodule B V} {T : Submodule B W}
    {ψ : (H ⊗[B] W) →ₗ[A] M} (hψ : ExactSupport T ψ)
    (f : V ≃ₗ[B] W) (hf : C.map f.toLinearMap = T) :
    ExactSupport C (ψ.comp (push f.toLinearMap)) := by
  constructor
  · ext x
    rw [LinearMap.mem_ker,LinearMap.comp_apply,← LinearMap.mem_ker,hψ.kernel,in_range,in_range,← hf]
    simp only [natural,Submodule.mem_map,LinearEquiv.coe_coe,f.injective.eq_iff,exists_eq_right]
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (push_onto f.surjective),Submodule.map_top]
  exact hψ.saturated

end PlaneTorsion
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module IntegralLines PlaneAlgebra PlaneTorsion SeriesLocal DiagonalRegular
open RingBalance PlaneKoszul KoszulExterior PrincipalParts PlaneLines
open scoped TensorProduct
attribute [local instance] axesOrder
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "T" => Full D
local notation "E" => Both Bool D
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (ratio D (letters e) ∘ v)
local notation "δ" => form (tailRel D (letters e) v)
local notation "x" => (X false : A)
local notation "y" => (X true : A)
local notation "fl" => lft D A
local notation "N" => PrincipalParts.Plane D ⊗[D] (⋀[D]^2 (V e))
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 1100000

include hb

theorem origin_full (n : ℕ) :
    FullComparison (V:=↥(V e)) (W:=D ⊗[ℤ] G) (b.baseChange D) (V e).subtype
      d x y n := by
  have hn : area (coordAxis p false) (coordAxis p true) ≠ 0 := by simp [area,coordAxis]
  have h := integral_full e b hb hn n
  rw [direction,direction,unit_axis,unit_axis,add_sub_cancel_left,add_sub_cancel_left] at h
  exact h

/-- The actual comparison isomorphism for total degree zero at the origin. -/
def origin : FullSupportGroup d x y 2 ≃ₗ[A] N :=
  (origin_full e b hb 2).identify (lattice_split e b hb)

def sectionMap : N →ₗ[A] (E ⧸ (δ).range) :=
  (psi (tail_diagonal e b)).comp (push (PlaneLines.square (coordinates e b hb)).toLinearMap)

theorem section_exact (he : Function.Injective e) :
    ExactSupport (boundaries (V:=↥(V e)) (W e)) (sectionMap e b hb) := by
  have hl := compare_pairs (X:=↥(V e)) (Y:=I → D) (coordinates e b hb) (W e) (relators e b)
    (actual_pair e b hb he) (relators_in e b hb)
  unfold sectionMap
  exact ExactSupport.pull (M:=E ⧸ (δ).range) (V:=↥(⋀[D]^2 (V e))) (W:=↥(⋀[D]^2 (I → D)))
    (C:=boundaries (V:=↥(V e)) (W e)) («T»:=lineSpan e b)
    (exact_comparison e b he hb) (PlaneLines.square (coordinates e b hb)) hl

def atOrigin (k : ℕ) (z : (low d).cycles (fl x ^ k) (fl y ^ k)) : N :=
  origin e b hb ((window d 2).into (fl x) (fl y) A k
    (Submodule.Quotient.mk (encode d _ _ z)))

theorem origin_symbol (k : ℕ) (z : (low d).cycles (fl x ^ k) (fl y ^ k)) :
    push (PlaneLines.square (coordinates e b hb)).toLinearMap (atOrigin e b hb k z) =
      fullSymbol k z.val.2.2.2 := by
  have h := (origin_full e b hb 2).on_class (lattice_split e b hb) k (encode d _ _ z)
  have h' := congrArg (onExterior x y 2 (tail b p)) h
  have ht := cut_read (p:=p) b x y 2 k z.val.2.2.2
  rw [fullSymbol,two_send]
  have hc := onExterior_comp x y 2 (V e).subtype (tail b p) (atOrigin e b hb k z)
  exact hc.symm.trans (h'.trans ht.symm)

theorem origin_onto (w : N) :
    ∃ k, ∃ z : (low d).cycles (fl x ^ k) (fl y ^ k), atOrigin e b hb k z = w := by
  let u := (origin e b hb).symm w
  have hh := (window d 2).representative (fl x) (fl y) A u
  let k := hh.choose
  have ht := hh.choose_spec
  have hz := decode d _ _ ht.choose
  have he := congrArg (fun t => (window d 2).into (fl x) (fl y) A k
    (Submodule.Quotient.mk t)) hz.choose_spec
  have he' := congrArg (origin e b hb) (he.trans ht.choose_spec)
  exact ⟨k,hz.choose,he'.trans ((origin e b hb).apply_symm_apply w)⟩

end PlaneDiagonal
end
