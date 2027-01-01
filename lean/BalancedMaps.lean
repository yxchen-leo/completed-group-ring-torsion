module

public import CompletedMaps

/-!
# Linear maps and retractions of algebraic balanced tensors
-/

@[expose] public section

namespace CompletedMaps
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]
variable (Γ : Subgroup G)

set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

abbrev Modulo (N : Submodule R V) := V ⧸ N

/-- Algebraic tensor in the group-element presentation of MO 300445. -/
abbrev T (R : Type) [CommRing R] (Γ : Subgroup G) :=
  Modulo (R := R) (V := C R G ⊗[R] C R G) (balancedRelations R Γ)

def rawPair {A : Type} [AddCommGroup A] [Module R A] (N : Submodule R (A ⊗[R] A)) :
    A →ₗ[R] A →ₗ[R] Modulo N :=
  (TensorProduct.mk R A A).compr₂ N.mkQ

def pair (R : Type) [CommRing R] (Γ : Subgroup G) :
    C R G →ₗ[R] C R G →ₗ[R] T R Γ :=
  rawPair (R := R) (A := C R G) (balancedRelations R Γ)

theorem raw_eq {A : Type} [AddCommGroup A] [Module R A] (N : Submodule R (A ⊗[R] A))
    {a b c d : A} (h : a ⊗ₜ[R] b - c ⊗ₜ[R] d ∈ N) :
    rawPair N a b = rawPair N c d := (Submodule.Quotient.eq N).mpr h

theorem pair_bal {g : G} (hg : g ∈ Γ) (x y : C R G) :
    pair R Γ (x * groupElement R g) y = pair R Γ x (groupElement R g * y) :=
  raw_eq (R := R) (A := C R G) (balancedRelations R Γ) (a := x * groupElement R g)
    (b := y) (c := x) (d := groupElement R g * y)
    (Submodule.subset_span ⟨x,y,⟨g,hg⟩,rfl⟩)

def Balanced (f : C R G →ₗ[R] C R G →ₗ[R] V) : Prop :=
  ∀ g ∈ Γ, ∀ x y, f (x * groupElement R g) y = f x (groupElement R g * y)

def rawLift {A : Type} [AddCommGroup A] [Module R A] (s : Set (A ⊗[R] A))
    (f : A →ₗ[R] A →ₗ[R] V) (h : ∀ x ∈ s, TensorProduct.lift f x = 0) :
    Modulo (Submodule.span R s) →ₗ[R] V :=
  (Submodule.span R s).liftQ (TensorProduct.lift f)
    (Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h x hx))

theorem raw_induction {A : Type} [AddCommGroup A] [Module R A]
    (N : Submodule R (A ⊗[R] A)) {P : Modulo N → Prop}
    (ht : ∀ a b, P (rawPair N a b)) (ha : ∀ x y, P x → P y → P (x+y)) (z : Modulo N) :
    P z :=
  (N.mkQ_surjective z).elim fun t he =>
    he ▸ TensorProduct.inductionOn (motive := fun w => P (N.mkQ w)) t ht
       (fun x y hx hy => (map_add N.mkQ x y).symm ▸ ha _ _ hx hy)

def lift (f : C R G →ₗ[R] C R G →ₗ[R] V) (h : Balanced Γ f) : T R Γ →ₗ[R] V := by
  refine rawLift (R := R) (A := C R G) {t | ∃ (a b : C R G) (g : Γ),
    t = ((a * groupElement R (g : G)) ⊗ₜ[R] b) - (a ⊗ₜ[R] (groupElement R (g:G) * b))} f ?_
  rintro _ ⟨a,b,g,rfl⟩
  rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, h _ g.property, sub_self]

@[simp] theorem lift_pair (f : C R G →ₗ[R] C R G →ₗ[R] V) (h : Balanced Γ f)
    (x y : C R G) : lift Γ f h (pair R Γ x y) = f x y := rfl

@[elab_as_elim] theorem pair_induction {P : T R Γ → Prop} (z : T R Γ)
    (ht : ∀ a b, P (pair R Γ a b)) (ha : ∀ x y, P x → P y → P (x+y)) : P z :=
  raw_induction (R := R) (A := C R G) (balancedRelations R Γ) (P := P) ht ha z

theorem tensor_ext (F L : T R Γ →ₗ[R] V)
    (h : ∀ x y, F (pair R Γ x y) = L (pair R Γ x y)) (z : T R Γ) : F z = L z :=
  pair_induction Γ (P := fun t => F t = L t) z h
    (fun x y hx hy => (map_add F x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add L x y).symm))

def pushTensor (R : Type) [CommRing R] (Δ : Subgroup H) (φ : G →* H) (h : Continuous φ)
    (hφ : ∀ g ∈ Γ, φ g ∈ Δ) : T R Γ →ₗ[R] T R Δ := by
  refine lift Γ ((pair R Δ).compl₁₂ (push R φ h).toLinearMap (push R φ h).toLinearMap) ?_
  intro g hg x y
  simpa only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, map_mul, push_element]
    using pair_bal Δ (hφ g hg) (push R φ h x) (push R φ h y)

@[simp] theorem pushTensor_pair (Δ : Subgroup H) (φ : G →* H) (h : Continuous φ)
    (hφ : ∀ g ∈ Γ, φ g ∈ Δ) (x y : C R G) :
    pushTensor Γ R Δ φ h hφ (pair R Γ x y) = pair R Δ (push R φ h x) (push R φ h y) := rfl

def Summand (R V W : Type) [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] : Prop :=
  ∃ (i : V →ₗ[R] W) (π : W →ₗ[R] V), Function.LeftInverse π i

theorem summand_of_retraction (R : Type) [CommRing R] (Δ : Subgroup H)
    (φ : G →* H) (hφ : Continuous φ) (i : ∀ g ∈ Γ, φ g ∈ Δ)
    (ψ : H →* G) (hψ : Continuous ψ) (j : ∀ g ∈ Δ, ψ g ∈ Γ)
    (hi : Function.LeftInverse ψ φ) : Summand R (T R Γ) (T R Δ) := by
  refine ⟨pushTensor Γ R Δ φ hφ i, pushTensor Δ R Γ ψ hψ j,
    tensor_ext Γ ((pushTensor Δ R Γ ψ hψ j).comp (pushTensor Γ R Δ φ hφ i)) LinearMap.id ?_⟩
  exact fun x y => congrArg₂ (fun a b => pair R Γ a b)
    (push_split φ hφ ψ hψ hi x) (push_split φ hφ ψ hψ hi y)

/-- Section 5.2. This also applies when either factor is nonabelian. -/
theorem product_summand (R : Type) [CommRing R] (Δ : Subgroup H) :
    Summand R (T R Γ) (T R (Γ.prod Δ)) :=
  summand_of_retraction Γ R (Γ.prod Δ)
    (MonoidHom.inl G H) (continuous_id.prodMk continuous_const) (fun _ hg => ⟨hg,Δ.one_mem⟩)
    (MonoidHom.fst G H) continuous_fst (fun _ hg => hg.1) (fun _ => rfl)

def quotientIso {W : Type} [AddCommGroup W] [Module R W] (N : Submodule R V)
    (F : V →ₗ[R] W) (h : Function.Surjective F) (hk : F.ker = N) :
    Modulo N ≃ₗ[R] W :=
  (Submodule.quotEquivOfEq N _ hk.symm).trans (F.quotKerEquivOfSurjective h)

def rawIso {A : Type} [AddCommGroup A] [Module R A] (N : Submodule R (A ⊗[R] A))
    (F : (A ⊗[R] A) →ₗ[R] V) (h : Function.Surjective F) (hk : F.ker = N) :
    Modulo N ≃ₗ[R] V :=
  quotientIso (R := R) (V := A ⊗[R] A) (W := V) N F h hk

/-- Transfer a surjective presentation with the specified kernel. -/
def presented (F : (Completed R G ⊗[R] Completed R G) →ₗ[R] V)
    (h : Function.Surjective F) (hk : F.ker = balancedRelations R Γ) :
    T R Γ ≃ₗ[R] V :=
  rawIso (R := R) (A := C R G) (V := V) (balancedRelations R Γ) F h hk

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower

set_option maxHeartbeats 600000 in
/-- In the commutative case, interpret the presentation as Mathlib's tensor
over the ordinary subgroup algebra. -/
def ordinary (R : Type) [CommRing R] {A : Type} [CommGroup A] [TopologicalSpace A]
    (Δ : Subgroup A) :
    T R Δ ≃ₗ[R] (↥(Completed R A) ⊗[MonoidAlgebra R Δ] ↥(Completed R A)) :=
  presented Δ (R := R) (V := ↥(Completed R A) ⊗[MonoidAlgebra R Δ] ↥(Completed R A))
    (TensorBalance.project R (MonoidAlgebra R Δ) (Completed R A))
    (TensorBalance.onto R Δ) (TensorBalance.kernel R Δ)

end

end CompletedMaps
