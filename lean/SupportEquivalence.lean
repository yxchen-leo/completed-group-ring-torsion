module

public import SupportedLimit

/-!
Reading the last component of a supported cycle gives an actual
linear isomorphism on the direct limit, including the coefficient
formula on representatives. Only finite freeness of the two lower
terms and vanishing of two differentials on thickenings are used.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module PrincipalParts RingTheory.Sequence
open scoped TensorProduct
variable {A E T P L Q : Type} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup T] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [Module E T] [Module E P] [Module E L] [Module E Q]
  (K : Low E T P L Q) (x y : A) (μ : E →ₐ[A] A)
local notation "l" => algebraMap A E

structure Calculation : Prop where
  stage : ∀ n : ℕ, K.Stage (l x ^ n) (l y ^ n)
  bound : ∀ n : ℕ, K.thickBound (l x ^ n) (l y ^ n) = multiples L (l x ^ n) (l y ^ n)
  coefficient : ∀ (n : ℕ) (t : E), atLevel x y n (μ t) = 0 ↔
    t ∈ multiples E (l x ^ n) (l y ^ n)

theorem calculate [Module.Finite E T] [Free E T] [Module.Finite E P] [Free E P]
    (ha : IsWeaklyRegular A [x,y])
    (he : ∀ n : ℕ, IsWeaklyRegular E [l x ^ n,l y ^ n])
    (hc : ∀ (n : ℕ) (t : E), t ∈ Ideal.span {l x ^ n,l y ^ n} ↔
      μ t ∈ Ideal.span {x^n,y^n})
    (hb : ∀ (n : ℕ) (w : L), K.b w ∈ multiples P (l x ^ n) (l y ^ n))
    (hd : ∀ (n : ℕ) (w : Q), K.c w ∈ multiples L (l x ^ n) (l y ^ n)) :
    K.Calculation x y μ := by
  constructor
  · intro n
    obtain ⟨hi,hm⟩ := regular_iff.mp (he n)
    refine ⟨?_,middle_free T hm,middle_free P hm,?_⟩
    · let b := Free.chooseBasis E T
      intro u v h
      apply b.repr.injective
      ext i
      apply hi
      simpa only [map_smul,Finsupp.smul_apply] using congrArg (fun s => b.repr s i) h
    intro w
    obtain ⟨u,v,hw⟩ := hb n w
    exact ⟨-v,u,by rw [hw,smul_neg,sub_neg_eq_add]⟩
  · intro n
    apply le_antisymm
    · rintro _ ⟨a,b,q,rfl⟩
      exact Submodule.add_mem _ ⟨b,-a,by rw [smul_neg,sub_eq_add_neg]⟩ (hd _ _)
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-b,a,0,by simp⟩
  intro n t
  rw [exact_denominator ha,multiple_ideal,multiple_ideal,hc]

namespace Calculation
variable {K x y μ}
variable {B V J : Type} [CommRing B] [Algebra B A] [AddCommGroup V] [Module B V]
  [Fintype J] [Module A T] [Module A P] [Module A L]
  [IsScalarTower A E T] [IsScalarTower A E P] [IsScalarTower A E L]
  (C : K.Calculation x y μ) (b : Basis J B V) (e : Basis J E L)
include C

omit [Module A T] [Module A P] [IsScalarTower A E T] [IsScalarTower A E P] in
theorem vanishes (n : ℕ) (z : K.cycles (l x ^ n) (l y ^ n)) :
    readTop x y μ b e n (K.top _ _ z) = 0 ↔ z ∈ K.bounds (l x ^ n) (l y ^ n) := by
  rw [readTop_kernel _ _ _ _ _ _ (C.coefficient n),← C.bound n]
  exact (K.boundary_iff _ _ (C.stage n).regular (C.stage n).syzygy z.property).symm

def project (n : ℕ) : K.Level (l x) (l y) n →ₗ[A] PrincipalParts.H x y ⊗[B] V :=
  ((K.bounds (l x ^ n) (l y ^ n)).restrictScalars A).liftQ
    ((readTop x y μ b e n).comp ((K.top _ _).restrictScalars A))
    (fun z hz => (C.vanishes b e n z).mpr hz)

theorem project_mk (n : ℕ) (z : K.cycles (l x ^ n) (l y ^ n)) :
    C.project b e n (Submodule.Quotient.mk z) =
      readTop x y μ b e n (K.top _ _ z) := rfl

theorem projects (i j : ℕ) (h : i ≤ j) (w : K.Level (l x) (l y) i) :
    C.project b e j (K.advance (l x) (l y) A i j h w) = C.project b e i w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change readTop x y μ b e (i+k) ((nextPair (l x) (l y) i (i+k) h).det • K.top _ _ z) =
    readTop x y μ b e i (K.top _ _ z)
  rw [nextPair_det,Nat.add_sub_cancel_left,← map_mul,← map_pow,
    IsScalarTower.algebraMap_smul,readTop_grows]

def comparison :
    K.Supported (l x) (l y) A →ₗ[A] PrincipalParts.H x y ⊗[B] V :=
  Module.DirectLimit.lift A ℕ _ _ (C.project b e) (C.projects b e)

theorem value (n : ℕ) (z : K.cycles (l x ^ n) (l y ^ n)) :
    C.comparison b e (K.into (l x) (l y) A n (Submodule.Quotient.mk z)) =
      readTop x y μ b e n (K.top _ _ z) :=
  Module.DirectLimit.lift_of (C.project b e) (C.projects b e) _

theorem inj : Function.Injective (C.comparison b e) := by
  let := Module.addCommMonoidToAddCommGroup A (M := K.Supported (l x) (l y) A)
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  obtain ⟨n,z,rfl⟩ := K.representative _ _ _ w
  rw [C.value,C.vanishes] at hw
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hw,map_zero]

variable [Module B L] [IsScalarTower B A L]
theorem onto : Function.Surjective (C.comparison b e) := by
  intro w
  obtain ⟨n,z,rfl⟩ := readTop_surj x y μ b e (b.constr B e) (b.constr_basis B e) w
  obtain ⟨u,v,t,hz⟩ := (C.stage n).lift z
  let a : K.cycles (l x ^ n) (l y ^ n) := ⟨(t,u,v,z),hz⟩
  exact ⟨K.into _ _ _ n (Submodule.Quotient.mk a),C.value b e n a⟩

def equiv : K.Supported (l x) (l y) A ≃ₗ[A] PrincipalParts.H x y ⊗[B] V :=
  LinearEquiv.ofBijective _ ⟨C.inj b e,C.onto b e⟩

end Calculation
end Support.Low
end
