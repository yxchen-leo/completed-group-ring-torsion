module

public import PlaneTorsion

/-!
A cyclic coefficient module gives the left module of principal parts
modulo the order. The additive cyclic isomorphism need not be given with
any compatibility data over the p-adic integers.
-/

@[expose] public section

noncomputable section
namespace PrincipalParts
open PlaneTorsion TensorProduct
open scoped TensorProduct

variable {p k : ℕ} [hp : Fact p.Prime] {F : Type} [AddCommGroup F] [Module (PadicInt p) F]
    (g : ZMod (p^k) ≃+ F)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "H" => Plane (PadicInt p)
local notation "a" => (p : PadicInt p)^k

theorem generator_killed : a • g 1 = 0 := by
  rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,
    zero_mul,map_zero]

theorem scalar_generator (r : D) : r • g 1 = g (PadicInt.toZModPow k r) := by
  let z := PadicInt.toZModPow k r
  have he : r - (↑z.val : D) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at he
  obtain ⟨b,hb⟩ := he
  have hh : r • g 1 = (↑z.val : D) • g 1 := by
    rw [← sub_eq_zero,← sub_smul,hb,mul_comm,mul_smul,generator_killed,smul_zero]
  rw [hh,Nat.cast_smul_eq_nsmul,← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem scalar_ker (r : D) : r • g 1 = 0 ↔ a ∣ r := by
  rw [scalar_generator,map_eq_zero_iff g g.injective,← RingHom.mem_ker,
    PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

def generator_map : H →ₗ[A] H ⊗[D] F where
  toFun z := z ⊗ₜ[D] g 1
  map_add' _ _ := add_tmul _ _ _
  map_smul' c z := (smul_tmul' c z _).symm

theorem generator_onto : Function.Surjective (generator_map g) := by
  intro y
  induction y using TensorProduct.inductionOn with
  | add _ _ h h' =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨z,rfl⟩ := h'
    exact ⟨_,map_add _ x z⟩
  | tmul z v =>
    obtain ⟨x,rfl⟩ := g.surjective v
    refine ⟨(↑x.val : D) • z,?_⟩
    change ((↑x.val : D) • z) ⊗ₜ[D] g 1 = _
    rw [smul_tmul,scalar_generator,map_natCast,ZMod.natCast_zmod_val]

theorem generator_kernel : (generator_map g).ker = multiples p k := by
  ext z
  change z ⊗ₜ[D] g 1 = 0 ↔ ∃ w : H, (p^k : ℕ) • w = z
  constructor
  · intro hz
    have hd (i : ℕ × ℕ) : a ∣ expansion z i := by
      rw [← scalar_ker g,← array_tmul,hz,map_zero,Finsupp.zero_apply]
    choose c hc using hd
    have ha : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    let w : (ℕ × ℕ) →₀ D := Finsupp.onFinset (expansion z).support c (by
      intro i hi
      exact Finsupp.mem_support_iff.mpr ((hc i).trans_ne (mul_ne_zero ha hi)))
    refine ⟨expansion.symm w,expansion.injective ?_⟩
    rw [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow,map_smul,LinearEquiv.apply_symm_apply]
    exact Finsupp.ext fun i => (hc i).symm
  rintro ⟨w,rfl⟩
  rw [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow,smul_tmul,generator_killed,tmul_zero]

def cyclic_equiv : (H ⧸ multiples p k) ≃ₗ[A] H ⊗[D] F :=
  (Submodule.quotEquivOfEq _ _ (generator_kernel g).symm).trans
    ((generator_map g).quotKerEquivOfSurjective (generator_onto g))

end PrincipalParts
end
