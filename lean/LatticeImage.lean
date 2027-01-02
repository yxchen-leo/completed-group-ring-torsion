module

public import AllDegreeComparison
public import SupportedPlane

/-!
General support comparison in the lattice coordinates of the paper,
over the integers of the p-adic field and modulo any power of p.
The image is given inside the exterior power of the full lattice.
The map is specified on all cycles, and the correction to each
generator is computed in both coordinate directions.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra PrincipalParts KoszulExterior
open scoped TensorProduct
variable {B D I U W : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup U] [AddCommGroup W] [Module D U] [Module D W]
  [Fintype I] [LinearOrder I] (b : Basis I D U) (g : U →ₗ[D] W)
  {f h : MvPowerSeries Bool B} {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B}
local notation "E" => Both Bool B
local notation "S" => MvPowerSeries Bool B
local notation "l" => first B Bool
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 650000

/-- The image statement, with the value on every finite augmented cycle.
The ambient lattice is over D even in finite characteristic. -/
def SupportedImage (d : (I → E) →ₗ[E] E) (f h : S) (n : ℕ) : Prop :=
  ∃ j : Cohomology d f h n →ₗ[S] H f h ⊗[D] (⋀[D]^n W),
    Function.Injective j ∧ j.range = (onExterior f h n g).range ∧
    ∀ (k : ℕ) (z : (window d n).cycles (l f ^ k) (l h ^ k)),
      j ((window d n).into (l f) (l h) S k (Submodule.Quotient.mk z)) =
        onExterior f h n g (readTop f h diagonalMap (b.exteriorPower n)
          ((Pi.basisFun E I).exteriorPower n) k z.val.2.2.2)

theorem supported_image [IsNoetherianRing B] (hs : SupportPair f h) (hd : ∀ v, mu (d v) = 0)
    (r : W →ₗ[D] U) (hr : r.comp g = LinearMap.id) (n : ℕ) :
    SupportedImage b g d f h n := by
  let c := hs.comparison b hd n
  refine ⟨(onExterior f h n g).comp c.toLinearMap,(onExterior_inj f h n g r hr).comp c.injective,?_,?_⟩
  · rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  intro k z
  have hv := congrArg (onExterior f h n g) (hs.comparison_value b hd n k z)
  exact hv

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra PrincipalParts IntegralLines KoszulExterior
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "T" => D ⊗[ℤ] G

def kernelBasis : Basis I D (V e) := (Pi.basisFun D I).map (coordinates e b hb).symm

theorem kernelBasis_val (i : I) :
    (kernelBasis e b hb i).val =
    (b.baseChange D) (.inr i) -
      ((e (b (.inr i))).1 • (b.baseChange D) (.inl false) +
       (e (b (.inr i))).2 • (b.baseChange D) (.inl true)) := by
  classical
  let c := b.baseChange D
  let a := e (b (.inr i))
  let v := c (.inr i) - (a.1 • c (.inl false) + a.2 • c (.inl true))
  have hv : v ∈ V e := by
    have ht : evalPlane e (c (.inr i)) = a := by
      unfold c
      rw [Basis.baseChange_apply,evalPlane,LinearMap.liftBaseChange_tmul,one_smul]
    unfold v c
    rw [LinearMap.mem_ker,map_sub,map_add,map_smul,map_smul,eval_axis e b hb,eval_axis e b hb,
      ← build_axes,ht,sub_self]
  suffices kernelBasis e b hb i = ⟨v,hv⟩ from congrArg Subtype.val this
  apply (coordinates e b hb).injective
  rw [kernelBasis,Basis.map_apply,LinearEquiv.apply_symm_apply,coordinates_apply]
  simp only [v,c,map_sub,map_add,map_smul,tail_axis,smul_zero,add_zero,sub_zero]
  funext j
  rw [tail_entry,Basis.repr_self,Pi.basisFun_apply]
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

variable [LinearOrder I]
variable {B : Type} [CommRing B] [Algebra (PadicInt p) (MvPowerSeries Bool B)]
  {f h : MvPowerSeries Bool B} {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B}
local notation "E" => Both Bool B
local notation "S" => MvPowerSeries Bool B
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 400000

abbrev LatticeImage (d : (I → E) →ₗ[E] E) (f h : S) (n : ℕ) :=
  SupportedImage («D»:=D) (U:=↥(V e)) (W:=T) (kernelBasis e b hb) (V e).subtype d f h n

theorem lattice_image [IsNoetherianRing B] (hs : SupportPair f h)
    (hd : ∀ v, mu (d v) = 0) (n : ℕ) : LatticeImage e b hb d f h n := by
  let r := (coordinates e b hb).symm.toLinearMap.comp (tail b p)
  have hr : r.comp (V e).subtype = LinearMap.id :=
    LinearMap.ext fun x => (coordinates e b hb).symm_apply_apply x
  have h' := supported_image («D»:=D) (U:=↥(V e)) (W:=T) (kernelBasis e b hb)
    (V e).subtype hs hd r hr n
  exact h'

local notation "v" => (Multiplicative.ofAdd ∘ b)
variable {x y : PadicInt p × PadicInt p}

theorem integral_image (hne : area x y ≠ 0) (n : ℕ) :
    LatticeImage e b hb (SeriesLocal.form (tailRel D (letters e) v))
      (direction x) (direction y) n :=
  lattice_image e b hb (character_pair hne) (tail_diagonal e b) n

def changeLetters (ρ : D →+* B) : Multiplicative G →* S :=
  (MvPowerSeries.map ρ).toMonoidHom.comp (letters e)

omit [LinearOrder I] [Algebra (PadicInt p) (MvPowerSeries Bool B)] in
theorem changed_diagonal (ρ : D →+* B) (u : I → E) :
    mu (SeriesLocal.form (tailRel B (changeLetters e ρ) v) u) = 0 := by
  rw [tail_system]
  exact diagonal_system _ _ _

theorem finite_image (hne : area x y ≠ 0) (a n : ℕ) :
    let ρ := PadicInt.toZModPow (p:=p) a
    letI := ((algebraMap (ZMod (p^a)) (MvPowerSeries Bool (ZMod (p^a)))).comp ρ).toAlgebra
    LatticeImage e b hb (SeriesLocal.form (tailRel _ (changeLetters e ρ) v))
      (MvPowerSeries.map ρ (direction x)) (MvPowerSeries.map ρ (direction y)) n := by
  let ρ := PadicInt.toZModPow (p:=p) a
  let := ((algebraMap (ZMod (p^a)) (MvPowerSeries Bool (ZMod (p^a)))).comp ρ).toAlgebra
  have h' := lattice_image e b hb (prime_power_pair hne a) (changed_diagonal e b ρ) n
  exact h'

end PlaneDiagonal
end
