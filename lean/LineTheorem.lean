module

public import LineBalance
public import LineEquations

/-!
The direct Koszul proof for every finitely generated dense subgroup of
the line. Choose and normalize a unit basis element and identify the
zeroth homology ring on pure tensors.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open PlaneDiagonal OMA.S_mo_300445 Module CompletedMaps CyclicAmbient
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {I J : Type}
    (Γ : Subgroup (Multiplicative (PadicInt p)))
local notation "D" => PadicInt p
local notation "Z" => Multiplicative (PadicInt p)
local notation "S" => MvPowerSeries Unit (PadicInt p)
local notation "Ω" => CompletedMaps.C (PadicInt p) (Multiplicative (PadicInt p))
local notation "Λ" => lineLattice Γ

theorem line_unit (b : Basis J ℤ (lineLattice Γ)) (hd : Dense (Γ : Set Z)) :
    ∃ j, IsUnit (b j).val := by
  by_contra! he
  let C := IsLocalRing.maximalIdeal D
  have hz : (1:D) ∈ C := by
    refine (line_dense Γ hd).induction_on (p:=fun z => z ∈ C) _ (closed_nonunits p) ?_
    intro x
    have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq];trivial
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨j,rfl⟩ := h; exact he j
    | zero => rw [map_zero]; exact C.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
    | smul n x _ hx => rw [map_smul];exact C.smul_of_tower_mem n hx
  exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) hz

theorem choose_line (hg : Γ.FG) (hd : Dense (Γ : Set Z)) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis (Option I) ℤ (lineLattice Γ)),
      IsUnit (b none).val := by
  let : Module.Finite ℤ (Λ) := line_finite Γ hg
  let : Module.Free ℤ (Λ) := Module.free_of_finite_type_torsion_free'
  let b := finBasis ℤ (Λ)
  obtain ⟨j,hj⟩ := line_unit Γ b hd
  refine ⟨{i // i ≠ j},inferInstance,b.reindex (Equiv.optionSubtypeNe j).symm,?_⟩
  rw [Basis.reindex_apply,Equiv.symm_symm]
  exact hj

def scale (u : Dˣ) : Z →* Z :=
  AddMonoidHom.toMultiplicative (LinearEquiv.smulOfUnit (M:=D) u).toLinearMap.toAddMonoidHom

theorem cont_scale (u : Dˣ) : Continuous (scale u) :=
  show Continuous (fun x : D => (u:D) * x) from continuous_const.mul continuous_id

theorem inverse_scale (u : Dˣ) : Function.LeftInverse (scale u⁻¹) (scale u) := by
  intro x
  change Multiplicative.ofAdd (↑u⁻¹ * (↑u * x.toAdd)) = _
  rw [← mul_assoc,Units.inv_mul,one_mul]
  rfl

def rescale (u : Dˣ) : Ω ≃ₐ[D] Ω :=
  AlgEquiv.ofAlgHom (push D _ (cont_scale u)) (push D _ (cont_scale u⁻¹))
    (AlgHom.ext (push_split _ (cont_scale u⁻¹) _ (cont_scale u)
      (by simpa using inverse_scale u⁻¹)))
    (AlgHom.ext (push_split _ (cont_scale u) _ (cont_scale u⁻¹) (inverse_scale u)))

def chart (u : Dˣ) : Ω ≃ₐ[D] S := (rescale u).trans lineSeries

theorem chart_element (u : Dˣ) (z : Z) :
    chart u (groupElement D z) = symbol p (scale u z) :=
  (congrArg (lineSeries (p:=p)) (push_element _ (cont_scale u) z)).trans (series_element _)

variable (b : Basis (Option I) ℤ (lineLattice Γ)) (u : (PadicInt p)ˣ)

def normalized : Option I → D := fun i => ↑u * (b i).val

theorem normalized_independent : LinearIndependent ℤ (normalized Γ b u) := by
  let f := (LinearEquiv.smulOfUnit (M:=D) u).toLinearMap.restrictScalars ℤ
  exact b.linearIndependent.map' (f.comp (Λ).subtype)
    (LinearMap.ker_eq_bot.mpr ((LinearEquiv.smulOfUnit (M:=D) u).injective.comp
      (Submodule.subtype_injective _)))

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] tensorRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 470000

variable [Fintype I]

theorem coordinates (hu : normalized Γ b u none = 1) :
    ∃ e : lineTensor Γ ≃+* Hzero (normalized Γ b u),
      (∀ x, e (L Γ (chart u) x) = leftEdge (normalized Γ b u) x) ∧
      ∀ x, e (R Γ (chart u) x) = rightEdge (normalized Γ b u) x := by
  have h := line_balance Γ b (chart u)
  have he : letter Γ (chart u) ∘ Multiplicative.ofAdd ∘ b =
      symbol p ∘ Multiplicative.ofAdd ∘ normalized Γ b u := by
    funext i
    exact chart_element u (Multiplicative.ofAdd (b i).val)
  rw [he] at h
  exact h.equiv (present_zero _ hu)

theorem pure_coordinates (hu : normalized Γ b u none = 1) :
    ∃ e : lineTensor Γ ≃+* Hzero (normalized Γ b u),
      ∀ x y : Ω, e (x ⊗ₜ[MonoidAlgebra D Γ] y) =
        leftEdge (normalized Γ b u) (chart u x) * rightEdge (normalized Γ b u) (chart u y) := by
  obtain ⟨e,hl,hr⟩ := coordinates Γ b u hu
  refine ⟨e,fun x y => ?_⟩
  rw [← hl,← hr,← map_mul]
  apply congrArg e
  change _ = ((chart u).symm (chart u x) ⊗ₜ[MonoidAlgebra D Γ] (1:Ω)) *
    ((1:Ω) ⊗ₜ[MonoidAlgebra D Γ] (chart u).symm (chart u y))
  rw [AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,mul_one]

/-- Direct one-dimensional proof via localized Koszul exactness and integral
cycle lifting, valid also when there are no remaining letters. -/
theorem line_free (hg : Γ.FG) (hd : Dense (Γ : Set Z)) :
    IsAddTorsionFree (lineTensor Γ) := by
  classical
  obtain ⟨I,hi,b,hu⟩ := choose_line Γ hg hd
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let u := hu.unit⁻¹
  have hv : normalized Γ b u none = 1 := by
    change ↑hu.unit⁻¹ * (b none).val = 1
    exact Units.inv_mul hu.unit
  let e := (coordinates Γ b u hv).choose
  let : IsAddTorsionFree (Hzero (normalized Γ b u)) :=
    zeroth_torsion_free _ (normalized_independent Γ b u) hv
  exact Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective

end CyclicKoszul
end
