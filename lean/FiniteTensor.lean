module

public import OpenSubgroups

/-!
# Completed tensors over finite groups
-/

@[expose] public section

namespace CompletedMaps
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]
attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000
variable (Γ : Subgroup G)

theorem monoid_torsion_free [IsAddTorsionFree R] (Y : Type) [Monoid Y] :
    IsAddTorsionFree (MonoidAlgebra R Y) :=
  let e : MonoidAlgebra R Y ≃ₗ[R] (Y →₀ R) := MonoidAlgebra.coeffLinearEquiv R
  Function.Injective.isAddTorsionFree e.toLinearMap.toAddMonoidHom e.injective

theorem completed_torsion_free [IsAddTorsionFree R] : IsAddTorsionFree (C R G) :=
  letI : ∀ U : ON G, IsAddTorsionFree (Stage R U) :=
    fun U => monoid_torsion_free (G ⧸ U.toSubgroup)
  Function.Injective.isAddTorsionFree (Completed R G).val.toRingHom.toAddMonoidHom
    Subtype.val_injective

def collapse : T R Γ →ₗ[R] C R G :=
  lift Γ (LinearMap.mul R (C R G)) fun g _ x y => mul_assoc x (groupElement R g) y

theorem collapse_pair (a b : C R G) : collapse Γ (pair R Γ a b) = a*b := rfl

variable [Finite G] [T1Space G]

def trivialStage (G : Type) [Group G] [TopologicalSpace G] [Finite G] [T1Space G] :
    ON G := ⟨⟨⊥,isOpen_discrete _⟩, inferInstanceAs (⊥ : Subgroup G).Normal⟩

theorem proj_trivial_injective : Function.Injective (proj R (trivialStage G)) :=
  fun _ _ h => Subtype.ext (funext fun _ => coarser (show (⊥ : Subgroup G) ≤ _ from bot_le) h)

omit [AddCommGroup V] [Module R V] in
theorem finiteAt_all (f : C R G → V) : FiniteAt f :=
  ⟨trivialStage G, fun _ _ h => congrArg f (proj_trivial_injective h)⟩

def finiteRing (R : Type) [CommRing R] (G : Type) [Group G] [TopologicalSpace G]
    [Finite G] [T1Space G] : C R G ≃ₐ[R] MonoidAlgebra R G :=
  (AlgEquiv.ofBijective (proj R (trivialStage G)) ⟨proj_trivial_injective, fun z =>
    (stage_agreement (LinearMap.id (R := R) (M := C R G)) LinearMap.id
      (fun _ => rfl) _ z).imp fun _ hx => hx.1⟩).trans
    (MonoidAlgebra.domCongr R R QuotientGroup.quotientBot)

theorem one_pair (hd : Dense (Γ : Set G)) (a b : C R G) :
    pair R Γ a b = pair R Γ 1 (a*b) :=
  let f := (pair R Γ).flip b
  let g := (pair R Γ 1).comp (LinearMap.mulRight R b)
  linear_ext (f := f) (g := g) (finiteAt_all f) (finiteAt_all g)
    (fun x => (congrArg f (one_mul (groupElement R x)).symm).trans
      (pair_bal Γ (g := x) (closure_minimal (Set.Subset.refl _) (isClosed_discrete (Γ : Set G)) (hd x)) 1 b)) a

def finiteTensor (hd : Dense (Γ : Set G)) : T R Γ ≃ₗ[R] C R G where
  toLinearMap := collapse Γ
  invFun := pair R Γ 1
  left_inv := tensor_ext Γ ((pair R Γ 1).comp (collapse Γ)) LinearMap.id
    (fun a b => (one_pair Γ hd a b).symm)
  right_inv a := one_mul a

theorem finite_formula (hd : Dense (Γ : Set G)) (R : Type) [CommRing R] :
    Nonempty (T R Γ ≃ₗ[R] MonoidAlgebra R G) :=
  ⟨(finiteTensor Γ hd).trans (finiteRing R G).toLinearEquiv⟩

/-- Finite-group case of Proposition 5.3. -/
theorem finite_torsion_free (hd : Dense (Γ : Set G)) (R : Type) [CommRing R]
    [IsAddTorsionFree R] : IsAddTorsionFree (T R Γ) :=
  letI : IsAddTorsionFree (C R G) := completed_torsion_free
  Function.Injective.isAddTorsionFree (finiteTensor Γ hd).toLinearMap.toAddMonoidHom
    (finiteTensor Γ hd).injective

end

end CompletedMaps
