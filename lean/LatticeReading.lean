module

public import ForgetSupport

/-!
Read overlap numerators in the kernel lattice itself. On a supported
cycle this is exactly the isomorphism induced by multiplication.
In particular, zero is detected already at the initial denominator.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion
open scoped TensorProduct
variable {D V W : Type} [CommRing D]
  [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]
local notation "H" => PrincipalParts.Plane D
local notation "S" => MvPowerSeries Bool D

def base (f : V ≃ₗ[D] W) : H ⊗[D] V ≃ₗ[S] H ⊗[D] W :=
  LinearEquiv.ofBijective (push f.toLinearMap)
    ⟨push_injective f.injective,push_onto f.surjective⟩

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


local notation "L" => ⋀[T]^2 (Bool ⊕ I → T)
local notation "W₂" => ⋀[D]^2 (I → D)
local notation "K" => low (d)
local notation "F" => PrincipalParts.Plane D ⊗[D] W₂
abbrev latticeAction : Module T (N) := Module.compHom (N) (diag D)
attribute [local instance] latticeAction diagonalFullAction diagonalAction

include hb

def latticeFraction (k : ℕ) : (L) →ₗ[T] N where
  toFun w := (PlaneTorsion.base («D»:=D) (PlaneLines.square (M:=↥(V e)) («N»:=I → D) (coordinates e b hb))).symm (fullSymbol k w)
  map_add' _ _ := by rw [fullSymbol,map_add,map_add,map_add,map_add]; rfl
  map_smul' r w := by
    change _ = diag D r • (_ : N)
    rw [fullSymbol,map_smul,Extend.smul,symbol_scale,map_smul]
    rfl

theorem fraction_value (k : ℕ) (z : (K).cycles (fl x ^ k) (fl y ^ k)) :
    latticeFraction e b hb k z.val.2.2.2 = atOrigin e b hb k z := by
  let j := PlaneTorsion.base («D»:=D) (PlaneLines.square (M:=↥(V e)) («N»:=I → D) (coordinates e b hb))
  have h := congrArg j.symm (origin_symbol e b hb k z).symm
  exact h.trans (j.symm_apply_apply _)

theorem read_lattice : (K).Reading (fl x) (fl y) (latticeFraction e b hb) := by
  let π := Axes.drop (project D) (ratio D (letters e) ∘ v)
    (project_zero D (letters e) v (standard_letters e b hb))
  have hh : (low δ).Reading (project D (fl x)) (project D (fl y)) reader := by
    rw [project_left,project_left]
    exact reading (tail_diagonal e b)
  have hr := π.read_projection («F»:=F) (fun _ _ => rfl) reader hh
  let j := PlaneTorsion.base («D»:=D)
    (PlaneLines.square (M:=↥(V e)) («N»:=I → D) (coordinates e b hb))
  exact ⟨fun i w hw => (congrArg j.symm (hr.vanish i w hw)).trans (map_zero _),
    fun i k w => congrArg j.symm (hr.compatible i k w)⟩

omit hb in
theorem pair_origin : SupportPair x y := by
  have hn : area (coordAxis p false) (coordAxis p true) ≠ 0 := by simp [area,coordAxis]
  have h := character_pair hn
  rw [direction,direction,unit_axis,unit_axis,add_sub_cancel_left,add_sub_cancel_left] at h
  exact h

theorem origin_zero (k : ℕ) (z : (K).cycles (fl x ^ k) (fl y ^ k))
    (hz : atOrigin e b hb k z = 0) : z ∈ (K).bounds (fl x ^ k) (fl y ^ k) := by
  let c := standard_control (letters e) v (standard_letters e b hb) (pair_origin (p:=p))
  let t := Pi.basisFun T (Bool ⊕ I)
  have h := (origin_full e b hb 2).on_class (lattice_split e b hb) k (encode d _ _ z)
  have he := congrArg (onExterior x y 2 (V e).subtype) hz
  have h₀ := h.symm.trans (he.trans (map_zero _))
  have h₁ := ((c.detects (b.baseChange D) t 2).vanishes k (encode d _ _ z)).mp h₀
  exact (encode_bounds d (c.regular k) z).mp h₁

end PlaneDiagonal
end
