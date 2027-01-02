module

public import PlaneTorsion

/-!
Exact kernel and saturated image of the supported homology map.
Both properties transport across linear identifications of the
source and target. Torsion comparison follows without changing
the module structure on principal parts.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion
open PrincipalParts AddCommGroup Module
open scoped TensorProduct

variable {B V W M N : Type} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module B W] [AddCommGroup M] [AddCommGroup N]
  [Module (MvPowerSeries Bool B) M] [Module (MvPowerSeries Bool B) N]
local notation "A" => MvPowerSeries Bool B
local notation "H" => PrincipalParts.Plane B

theorem Supported.torsion {C : Submodule B V} (h : Supported C M) :
    Nonempty ((H ⊗[B] tor B (V ⧸ C)) ≃ₗ[A] tor A M) := by
  obtain ⟨ψ,hψ⟩ := h
  have ht : tor A M ≤ ψ.range := by
    intro x hx
    obtain ⟨n,hn,he⟩ := (mem x).mp hx
    exact hψ.saturated _ hn _ (by rw [he]; exact ψ.range.zero_mem)
  obtain ⟨e⟩ := identify _ ψ (push_onto C.mkQ_surjective)
    ((right_exact C).trans hψ.kernel.symm) ht
  exact ⟨tor_equiv.trans e⟩

theorem Supported.transfer {C : Submodule B V} {T : Submodule B W}
    (h : Supported T M) (f : V ≃ₗ[B] W) (hf : C.map f.toLinearMap = T)
    (g : M ≃ₗ[A] N) : Supported C N := by
  obtain ⟨ψ,hψ⟩ := h
  let π := push f.toLinearMap
  let φ := g.toLinearMap.comp (ψ.comp π)
  have hr (y : N) : y ∈ φ.range ↔ g.symm y ∈ ψ.range := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨π x,(g.symm_apply_apply _).symm⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := push_onto (g := f.toLinearMap) f.surjective x
    exact ⟨z,g.symm.injective ((g.symm_apply_apply _).trans
      ((congrArg ψ hz).trans hx))⟩
  refine ⟨φ,?_,?_⟩
  · ext x
    change g (ψ (π x)) = 0 ↔ _
    rw [map_eq_zero_iff g g.injective,← LinearMap.mem_ker,hψ.kernel,in_range,in_range,← hf]
    simp only [π,natural,Submodule.mem_map,LinearEquiv.coe_coe,f.injective.eq_iff,
      exists_eq_right]
  intro n hn y hy
  rw [hr,map_nsmul] at hy
  exact (hr y).mpr (hψ.saturated n hn _ hy)

end PlaneTorsion

namespace PlaneTorsion
open AddCommGroup
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
variable {V M : Type} [AddCommGroup V] [Module (PadicInt p) V]
  [Module.Finite (PadicInt p) V] [AddCommGroup M] [Module (MvPowerSeries Bool (PadicInt p)) M]
  [Module (PadicInt p) M] [IsScalarTower (PadicInt p) (MvPowerSeries Bool (PadicInt p)) M]

theorem exact_support (C : Submodule D V) (ψ : (H ⊗[D] V) →ₗ[A] M)
    (kill : ∀ z, ∀ v ∈ C, ψ (z ⊗ₜ[D] v) = 0)
    (lift : Division (push C.mkQ) ψ p) : ExactSupport C ψ := by
  constructor
  · rw [← right_exact]
    refine le_antisymm ?_ (push_kernel ψ C kill)
    intro x hx
    rw [LinearMap.mem_ker]
    apply array.injective
    rw [map_zero]
    ext j
    rw [Finsupp.zero_apply]
    apply PlaneSupport.separated (p := p)
    intro a _
    obtain ⟨y,_,hy⟩ := divisible _ _ _ lift x hx a
    exact ⟨array (push C.mkQ y) j,by rw [hy,map_nsmul,Finsupp.smul_apply]⟩
  intro n hn t ht
  apply (Submodule.Quotient.mk_eq_zero ψ.range).mp
  apply PlaneSupport.no_torsion (p := p) (saturated _ _ _ lift)
  exact (mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n,hn,by
      rw [← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ht⟩)

end PlaneTorsion
end
