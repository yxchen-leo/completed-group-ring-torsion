module

public import ClosedCongruences

/-!
# The envelope is a virtually abelian pro-p group
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct AllOrders Filter Topology
variable {p b : ℕ} [hp : Fact p.Prime]

theorem contract_line (x : Line p) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (x ^ (p^n)).toAdd) atTop (𝓝 (0 : ℤ_[p]))
  simpa only [toAdd_pow] using contractD x.toAdd

theorem contract_lattice (x : L p b (Plane p) (Line p)) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  simp only [Prod.pow_def]
  exact (tendsto_pi_nhds.mpr (fun i => by
      simpa only [Pi.pow_apply,Pi.one_apply] using contractG (x.1 i))).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun i => by
      simpa only [Pi.pow_apply,Pi.one_apply] using contract_line (x.2.1 i))).prodMk_nhds
      (contract_line x.2.2))

theorem contract_space (x : Space p b) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  obtain ⟨k,hk⟩ := p_group x.right
  let y := (x^(p^k)).left
  have he : (inl y : Space p b) = x^(p^k) :=
    SemidirectProduct.ext rfl ((right_pow x _).trans hk).symm
  have h := (cont_inl (p:=p) (b:=b)).continuousAt.tendsto.comp (contract_lattice y)
  apply (tendsto_add_atTop_iff_nat k).mp
  simpa only [Function.comp_def,map_pow,he,← pow_mul,← pow_add,Nat.add_comm k,map_one] using h

theorem contract_sub (H : Subgroup (Space p b)) (x : H) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) :=
  tendsto_subtype_rng.mpr (contract_space x.val)

theorem pro_sub (H : Subgroup (Space p b)) (U : OpenNormalSubgroup H) : IsPGroup p (H ⧸ U.toSubgroup) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n,hn⟩ := ((contract_sub H g).eventually (U.toOpenSubgroup.isOpen.mem_nhds
    (show 1 ∈ U.toOpenSubgroup from U.one_mem))).exists
  refine ⟨n,?_⟩
  change (QuotientGroup.mk' U.toSubgroup g)^(p^n) = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hn

theorem kernel_open (H : Subgroup (Space p b)) :
    IsOpen ((projection H).ker : Set H) :=
  (isOpen_discrete {(1 : PT p b)}).preimage (cont_right.comp continuous_subtype_val)

theorem kernel_abelian (H : Subgroup (Space p b)) :
    ∀ a b : (projection H).ker, a*b = b*a :=
  fun a b => (kernelEquiv H).symm.injective (by rw [map_mul,map_mul,mul_comm])

theorem virtual (H : Subgroup (Space p b)) :
    ∃ K : Subgroup H, IsOpen (K : Set H) ∧ K.FiniteIndex ∧
      ∀ x y : K, x*y = y*x :=
  ⟨(projection H).ker,kernel_open H,inferInstance,kernel_abelian H⟩

end

end TwoGenerators
