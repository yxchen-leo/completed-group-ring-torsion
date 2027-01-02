module

public import PlaneTensor

/-!
Reading the top component of an augmented cycle on a finite free module.
We prove the finite kernel test, the transition law and exhaustivity at a
common level, and verify evaluation against any compatible map.
-/

@[expose] public section

noncomputable section
namespace PrincipalParts
open Module TensorProduct
open scoped TensorProduct
variable {B A E V L J : Type} [CommRing B] [CommRing A] [Algebra B A] [CommRing E]
  [Algebra A E] [AddCommGroup L] [Module E L] [Module A L] [IsScalarTower A E L]
  [AddCommGroup V] [Module B V] [Fintype J]
  (x y : A) (μ : E →ₐ[A] A) (b : Basis J B V) (e : Basis J E L)

def readTop (n : ℕ) : L →ₗ[A] H x y ⊗[B] V where
  toFun w := ∑ j, atLevel x y n (μ (e.repr w j)) ⊗ₜ[B] b j
  map_add' w z := by
    simp only [map_add,Finsupp.add_apply,add_tmul,Finset.sum_add_distrib]
  map_smul' r w := by
    rw [← IsScalarTower.algebraMap_smul E r w]
    simp only [RingHom.id_apply,Finset.smul_sum,smul_tmul',map_smul,Finsupp.smul_apply,
      smul_eq_mul,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply]
    simp only [← smul_eq_mul,map_smul]

theorem readTop_apply (n : ℕ) (w : L) :
    readTop x y μ b e n w = ∑ j, atLevel x y n (μ (e.repr w j)) ⊗ₜ[B] b j := rfl

theorem readTop_basis (n : ℕ) (j : J) :
    readTop x y μ b e n (e j) = atLevel x y n 1 ⊗ₜ[B] b j := by
  classical
  rw [readTop_apply,e.repr_self,Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same,map_one]
  · intro i _ h
    rw [Finsupp.single_eq_of_ne h,map_zero,map_zero,zero_tmul]
  simp

theorem readTop_scale (n : ℕ) (t : E) (w : L) :
    readTop x y μ b e n (t • w) = μ t • readTop x y μ b e n w := by
  simp only [readTop_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
    Finset.smul_sum,smul_tmul']
  simp only [← smul_eq_mul,map_smul]

theorem readTop_grows (n k : ℕ) (w : L) :
    readTop x y μ b e (n+k) ((x*y)^k • w) = readTop x y μ b e n w := by
  rw [map_smul,readTop_apply,readTop_apply]
  simp only [Finset.smul_sum,smul_tmul',← map_smul,smul_eq_mul,transition]

def extract (j : J) : H x y ⊗[B] V →ₗ[B] H x y :=
  (TensorProduct.rid B _).toLinearMap.comp
    (TensorProduct.map LinearMap.id (b.coord j))

omit [Fintype J] in
theorem extract_tmul (j : J) (z : H x y) (v : V) :
    extract x y b j (z ⊗ₜ[B] v) = b.repr v j • z := by
  rw [extract,LinearMap.comp_apply,map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,rid_tmul,Basis.coord_apply]

theorem extract_readTop (n : ℕ) (w : L) (j : J) :
    extract x y b j (readTop x y μ b e n w) = atLevel x y n (μ (e.repr w j)) := by
  classical
  rw [readTop_apply,map_sum,Finset.sum_eq_single j]
  · rw [extract_tmul,b.repr_self,Finsupp.single_eq_same,one_smul]
  · intro i _ h
    rw [extract_tmul,b.repr_self,Finsupp.single_eq_of_ne h.symm,zero_smul]
  simp

theorem readTop_zero_iff (n : ℕ) (w : L) :
    readTop x y μ b e n w = 0 ↔ ∀ j, atLevel x y n (μ (e.repr w j)) = 0 := by
  constructor
  · intro h j
    rw [← extract_readTop x y μ b e n w j,h,map_zero]
  intro h
  rw [readTop_apply]
  exact Finset.sum_eq_zero (fun j _ => by rw [h j,zero_tmul])

theorem readTop_kernel (n : ℕ)
    (hc : ∀ t : E, atLevel x y n (μ t) = 0 ↔
      t ∈ Support.multiples E (algebraMap A E x ^ n) (algebraMap A E y ^ n))
    (w : L) : readTop x y μ b e n w = 0 ↔
      w ∈ Support.multiples L (algebraMap A E x ^ n) (algebraMap A E y ^ n) := by
  rw [readTop_zero_iff]
  simp only [hc]
  constructor
  · intro h
    rw [← e.sum_repr w]
    apply Submodule.sum_mem
    exact fun i _ => Support.from_coeff (h i) (e i)
  rintro ⟨u,v,rfl⟩ j
  rw [map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
  exact ⟨_,_,rfl⟩

variable [Module B L] [IsScalarTower B A L] (u : V →ₗ[B] L)
  (hu : ∀ j, u (b j) = e j)

include hu in
theorem readTop_lift (n : ℕ) (v : V) :
    readTop x y μ b e n (u v) = atLevel x y n 1 ⊗ₜ[B] v := by
  rw [← b.sum_repr v,map_sum,map_sum,tmul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [map_smul,hu,LinearMap.map_smul_of_tower,readTop_basis,tmul_smul])

include hu in
theorem readTop_surj (z : H x y ⊗[B] V) :
    ∃ n w, z = readTop x y μ b e n w := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨n,t,rfl⟩ := represent x y a
    refine ⟨n,t • u v,?_⟩
    rw [map_smul,readTop_lift x y μ b e u hu,smul_tmul',← map_smul,smul_eq_mul,mul_one]
  | add z t hz ht =>
    obtain ⟨n,a,rfl⟩ := hz
    obtain ⟨m,c,rfl⟩ := ht
    refine ⟨n+m,(x*y)^m • a + (x*y)^n • c,?_⟩
    rw [map_add,readTop_grows,Nat.add_comm n m,readTop_grows]

variable {M : Type} [AddCommGroup M] [Module A M] [Module E M]
  (f : L →ₗ[E] M) (ψ : H x y ⊗[B] V →ₗ[A] M)

omit [Module B L] [IsScalarTower B A L] in
theorem readTop_commute (n : ℕ)
    (hd : ∀ t w, f (t • w) = μ t • f w)
    (he : ∀ j, ψ (atLevel x y n 1 ⊗ₜ[B] b j) = f (e j)) (w : L) :
    ψ (readTop x y μ b e n w) = f w := by
  rw [← e.sum_repr w,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [readTop_scale,map_smul,readTop_basis,he,hd])

end PrincipalParts
end
