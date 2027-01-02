module

public import ExactSupport
public import CyclicCoefficients

/-!
A specified primitive vector in a cyclic saturation quotient gives an explicit
map from principal parts. Compute its kernel and its range before passing
to the quotient, so that the image of each fraction is retained.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion
open TensorProduct PrincipalParts
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {V M : Type}
  [AddCommGroup V] [Module (PadicInt p) V] [AddCommGroup M]
  [Module (MvPowerSeries Bool (PadicInt p)) M]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
variable {C : Submodule (PadicInt p) V}
  {ψ : (PrincipalParts.Plane (PadicInt p) ⊗[PadicInt p] V) →ₗ[MvPowerSeries Bool (PadicInt p)] M}
  (k : ℕ) (v : V)

def singleFactor (ψ : (H ⊗[D] V) →ₗ[A] M) : H →ₗ[A] M where
  toFun z := ψ (z ⊗ₜ[D] v)
  map_add' _ _ := by rw [add_tmul,map_add]
  map_smul' c z := by rw [← smul_tmul',map_smul]; rfl

theorem single_kernel (h : ExactSupport C ψ)
    (hv : ∀ r : D, r • v ∈ C ↔ (p : D)^k ∣ r) :
    (singleFactor v ψ).ker = multiples p k := by
  ext z
  change z ⊗ₜ[D] v ∈ ψ.ker ↔ ∃ w : H, (p^k : ℕ) • w = z
  rw [h.kernel,in_range]
  simp only [array_tmul,hv]
  constructor
  · intro hd
    choose c hc using hd
    have ha : (p:D)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    let w : (ℕ × ℕ) →₀ D := Finsupp.onFinset (expansion z).support c (by
      intro i hi
      exact Finsupp.mem_support_iff.mpr ((hc i).trans_ne (mul_ne_zero ha hi)))
    refine ⟨expansion.symm w,expansion.injective ?_⟩
    rw [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow,map_smul,LinearEquiv.apply_symm_apply]
    exact Finsupp.ext fun i => (hc i).symm
  rintro ⟨w,rfl⟩ i
  rw [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow,map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

theorem single_range (h : ExactSupport C ψ) (f : V →ₗ[D] D)
    (hv : ∀ r : D, r • v ∈ C ↔ (p : D)^k ∣ r)
    (hf : ∀ z : V, ∀ n : ℕ, 0 < n → n • z ∈ C → z - f z • v ∈ C) :
    (singleFactor v ψ).range = tor A M := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    rw [mem]
    refine ⟨p^k,pow_pos hp.out.pos _,?_⟩
    rw [← map_nsmul,← LinearMap.mem_ker,single_kernel k v h hv]
    exact ⟨z,rfl⟩
  intro t ht
  obtain ⟨n,hn,he⟩ := (mem t).mp ht
  have ht' := h.saturated n hn t (by rw [he]; exact ψ.range.zero_mem)
  obtain ⟨w,rfl⟩ := ht'
  have hw : n • w ∈ ψ.ker := by rw [LinearMap.mem_ker,map_nsmul,he]
  rw [h.kernel,in_range] at hw
  let z : H := expansion.symm ((array w).mapRange f (map_zero f))
  refine ⟨z,?_⟩
  change ψ (z ⊗ₜ[D] v) = ψ w
  symm
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,h.kernel,in_range]
  intro i
  rw [map_sub,Finsupp.sub_apply,array_tmul,show z = _ from rfl,LinearEquiv.apply_symm_apply,
    Finsupp.mapRange_apply]
  apply hf _ n hn
  simpa only [map_nsmul,Finsupp.smul_apply] using hw i

/-- Identifies the isomorphism on the specified generator, including the case k = 0. -/
theorem single_equiv (h : ExactSupport C ψ) (f : V →ₗ[D] D)
    (hv : ∀ r : D, r • v ∈ C ↔ (p : D)^k ∣ r)
    (hf : ∀ z : V, ∀ n : ℕ, 0 < n → n • z ∈ C → z - f z • v ∈ C) :
    ∃ e : (H ⧸ multiples p k) ≃ₗ[A] tor A M,
      ∀ z, (e ((multiples p k).mkQ z)).val = ψ (z ⊗ₜ[D] v) := by
  let a := Submodule.quotEquivOfEq _ _ (single_kernel k v h hv).symm
  let b := LinearEquiv.ofEq _ _ (single_range k v h f hv hf)
  exact ⟨(a.trans (singleFactor v ψ).quotKerEquivRange).trans b,fun _ => rfl⟩

end PlaneTorsion
end
