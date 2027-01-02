module

public import ThickKernel
public import ReadTop
public import ThickDiagonal

/-!
Vanishing of the full diagonal class at a given denominator is
equivalent to the augmented boundary condition. This test does not
delete a coordinate in the definition of the class.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module PrincipalParts Support RingTheory.Sequence
open scoped TensorProduct
variable {A E D P Q V J : Type} [CommRing A] [CommRing E] [Algebra A E]
  [CommRing D] [Algebra D A] [AddCommGroup V] [Module D V] [Fintype J]
  [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
  [Module A Q] [IsScalarTower A E Q]
  {π : Q →ₗ[E] P} {ι : P →ₗ[E] Q} {e g : Q}
  {d : Q →ₗ[E] E} {x y : A} {μ : E →ₐ[A] A}
local notation "Λ" n:max => (⋀[E]^n Q)
local notation "l" => algebraMap A E


omit [Module A Q] [IsScalarTower A E Q] in
theorem diagonal_zero (hd : ∀ u, μ (d u) = 0) (n : ℕ)
    (w : Λ (n+1)) (t : (Λ n) →ₗ[E] E) : μ (t (boundary d n w)) = 0 := by
  induction n with
  | zero =>
    induction w using pre_generators with
    | pre z a => rw [initial_rule,map_smul,smul_eq_mul,map_mul,hd,zero_mul]
    | zero => simp
    | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,add_zero]
    | smul r z hz => rw [map_smul,map_smul,smul_eq_mul,map_mul,hz,mul_zero]
  | succ k ih =>
    induction w using pre_generators with
    | pre z a =>
      rw [prefix_rule,map_sub,map_sub,map_smul,smul_eq_mul,map_mul,hd,zero_mul]
      exact sub_eq_zero.mpr (ih a (t.comp (prepend k z))).symm
    | zero => simp
    | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,add_zero]
    | smul r z hz => rw [map_smul,map_smul,smul_eq_mul,map_mul,hz,mul_zero]

theorem thick_zero (hd : ∀ u, μ (d u) = 0) (n i : ℕ) (b : Basis J D V)
    (c : Basis J E (Λ n)) {w : Λ n}
    (hw : w ∈ (window d n).thickBound (l x ^ i) (l y ^ i)) :
    readTop x y μ b c i w = 0 := by
  obtain ⟨u,v,z,rfl⟩ := hw
  change readTop x y μ b c i (_ + boundary d n z) = 0
  rw [readTop_zero_iff]
  intro j
  change atLevel x y i (μ (c.coord j _)) = 0
  rw [map_add (c.coord j),map_add μ,diagonal_zero hd,add_zero,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    map_sub,map_mul,map_mul,map_pow,map_pow,AlgHom.commutes,AlgHom.commutes,
    Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply]
  exact zero_of_num _ _ _ ⟨μ (c.coord j v), -μ (c.coord j u),by rw [smul_neg,sub_eq_add_neg];rfl⟩

omit [Module A Q] [IsScalarTower A E Q] in
theorem coeff_contained (u v a b : E) (n : ℕ) (c : Basis J E (Λ n)) (w : Λ n)
    (hw : ∀ j, c.repr w j ∈ multiples E u v ⊔ multiples E a b) :
    exteriorPower.map n π w ∈
      multiples (⋀[E]^n P) u v ⊔ multiples (⋀[E]^n P) a b := by
  rw [← c.sum_repr w,map_sum]
  refine Submodule.sum_mem _ ?_
  intro j _
  obtain ⟨r,hr,s,hs,he⟩ := Submodule.mem_sup.mp (hw j)
  rw [map_smul,← he,add_smul]
  exact Submodule.mem_sup.mpr ⟨_,from_coeff hr _,_,from_coeff hs _,rfl⟩

theorem regular_module {u v : E} (hu : IsWeaklyRegular E [u,v])
    (M : Type) [AddCommGroup M] [Module E M] [Free E M] [Module.Finite E M] :
    IsSMulRegular M u ∧ Middle M u v := by
  obtain ⟨hi,hm⟩ := regular_iff.mp hu
  refine ⟨?_,middle_free M hm⟩
  let b := Free.chooseBasis E M
  intro x y h
  apply b.repr.injective
  ext i
  apply hi
  simpa only [map_smul,Finsupp.smul_apply] using congrArg (fun s => b.repr s i) h

variable [Free E Q] [Module.Finite E Q] [Free E P] [Module.Finite E P]

theorem full_test (s : Split π ι e g) (hd : ∀ u, μ (d u) = 0) (n i : ℕ) (b : Basis J D V)
    (c : Basis J E (Λ n))
    (ha : IsWeaklyRegular E [l x ^ i,l y ^ i])
    (hr : OnSupport E (d e) (d g) (l x ^ i) (l y ^ i))
    (hc : ∀ t, atLevel x y i (μ t) = 0 →
      t ∈ multiples E (d e) (d g) ⊔ multiples E (l x ^ i) (l y ^ i))
    (z : (window d n).cycles (l x ^ i) (l y ^ i)) :
    readTop x y μ b c i z.val.2.2.2 = 0 ↔ z ∈ (window d n).bounds (l x ^ i) (l y ^ i) := by
  have ht := regular_module ha (beforeTwo E Q n)
  have hp := regular_module ha (prior E Q n)
  have hh := (window d n).boundary_iff _ _ ht.1 hp.2 z.property
  refine ⟨fun hz => hh.mpr ?_,fun hz => thick_zero hd n i b c (hh.mp hz)⟩
  rw [readTop_zero_iff] at hz
  apply s.thick_kernel d hr
  · exact coeff_contained _ _ _ _ n c _ (fun j => hc _ (hz j))
  exact ⟨z.val.2.2.1,-z.val.2.1,by
    change (window d n).b _ = _
    rw [z.property.2.2,smul_neg,sub_eq_add_neg]⟩

end KoszulExterior
end
