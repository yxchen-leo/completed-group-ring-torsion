module

public import ExteriorCancellation
public import LatticeCoordinates
public import FreeFractions
public import DenseAxes

/-!
Deletion of two rationally independent letters. The adjugate gives an
integral inverse up to the determinant. This suffices for injectivity on
the tensor with principal parts, before any reduction modulo p.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module IntegralLines
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
local notation "D" => PadicInt p
local notation "L" => (PadicInt p ⊗[ℤ] G)
local notation "B" => b.baseChange (PadicInt p)

section
variable {P : Type} [AddCommGroup P] [Module (PadicInt p) P]
    (u : P →ₗ[PadicInt p] (PadicInt p × PadicInt p)) (a c : P)
local notation "det" => area (u a) (u c)

def adjugateMap : P →ₗ[D] P where
  toFun v := det • v - (area (u v) (u c) • a + area (u a) (u v) • c)
  map_add' v w := by
    simp only [map_add,area,Prod.fst_add,Prod.snd_add]
    module
  map_smul' r v := by
    simp only [map_smul,area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
    module

theorem eval_adjugate (v : P) : u (adjugateMap u a c v) = 0 := by
  change u (_ - _) = _
  rw [map_sub,map_smul,map_add,map_smul,map_smul]
  ext <;> simp [area] <;> ring

theorem adjugate_first : adjugateMap u a c a = 0 := by
  change _ - _ = (0:P)
  rw [show area (u a) (u a) = 0 by unfold area;ring,zero_smul,add_zero,sub_self]

theorem adjugate_second : adjugateMap u a c c = 0 := by
  change _ - _ = (0:P)
  rw [show area (u c) (u c) = 0 by unfold area;ring,zero_smul,zero_add,sub_self]

theorem adjugate_ker {v : P} (h : u v = 0) : adjugateMap u a c v = det • v := by
  change _ - _ = det • v
  simp [h,area]

end

local notation "a₀" => (B) (Sum.inl false)
local notation "a₁" => (B) (Sum.inl true)

/-- The determinant gives a uniform denominator for the inverse on V. -/
theorem scaled_left :
    ∃ r : (I → D) →ₗ[D] V e, ∀ z : V e,
      r (tail b p z.val) =
        area (e (b (.inl false))) (e (b (.inl true))) • z := by
  let A := adjugateMap (evalPlane e) a₀ a₁
  let t := (Pi.basisFun D I).constr D (fun i => (B) (.inr i))
  let r : (I → D) →ₗ[D] V e := (A.comp t).codRestrict (V e)
    (fun w => eval_adjugate (evalPlane e) a₀ a₁ (t w))
  refine ⟨r,fun z => ?_⟩
  apply Subtype.ext
  have ht : t (tail b p z.val) = ∑ i, (B).repr z.val (.inr i) • (B) (.inr i) := by
    rw [← (Pi.basisFun D I).sum_repr (tail b p z.val),map_sum]
    exact Finset.sum_congr rfl (fun i hi => by
      rw [map_smul,Pi.basisFun_repr,tail_entry]
      simp only [t,Basis.constr_basis])
  have hs := (B).sum_repr z.val
  rw [Fintype.sum_sum_type,Fintype.sum_bool,← ht] at hs
  have ha := congrArg A hs
  simp only [map_add,map_smul,A,adjugate_first,adjugate_second,
    smul_zero,zero_add] at ha
  have hm (i : Bool) : evalPlane e ((B) (.inl i)) = e (b (.inl i)) := by
    rw [Basis.baseChange_apply,evalPlane,LinearMap.liftBaseChange_tmul,one_smul]
  have he := adjugate_ker (evalPlane e) a₀ a₁ (v:=z.val) z.property
  conv_rhs at he => rw [hm,hm]
  exact ha.trans he

open PrincipalParts in
theorem integral_projection {x y : D × D}
    (hx : e (b (.inl false)) = x) (hy : e (b (.inl true)) = y) (hd : area x y ≠ 0)
    (n : ℕ) :
    Function.Injective (onExterior (V:=↥(V e)) (W:=I → D) (direction x) (direction y) n
      ((tail b p).comp (V e).subtype)) := by
  let : Free D L := Free.of_basis (B)
  let : Module.Finite D L := Module.Finite.of_basis (B)
  have : Free D (V e) := Module.free_of_finite_type_torsion_free' (R:=D) (M:=↥(V e))
  have : Free D (H (direction x) (direction y)) := free_integral hd
  obtain ⟨r,hr⟩ := scaled_left e b
  rw [hx,hy] at hr
  have hh := exterior_cancel_inj (a:=area x y) (V:=↥(V e)) (W:=I → D) (direction x) (direction y) n
    ((tail b p).comp (V e).subtype) r (by
      intro z
      rw [LinearMap.comp_apply,Submodule.subtype_apply,hr]) hd
  exact hh

end PlaneDiagonal
end
