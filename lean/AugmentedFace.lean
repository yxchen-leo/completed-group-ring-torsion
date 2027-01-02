module

public import OrdinaryProjection

/-!
The value of the projected comparison is the constant component.
A surjective system of representatives with this value has image
exactly the kernel of restriction on ordinary degree zero.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra MvPowerSeries PlaneKoszul SeriesLocal RingBalance DiagonalRegular
variable {B I J : Type} [CommRing B] [IsNoetherianRing B] [Fintype I] [LinearOrder I]
  {d : (J → Full B) →ₗ[Full B] Full B}
  {δ : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B}
  (hd : ∀ u, mu (δ u) = 0) (π : ComplexMap (project B) d δ)
local notation "S" => MvPowerSeries Bool B
local notation "fl" => lft B (MvPowerSeries Bool B)
local notation "x" => (X false : S)
local notation "y" => (X true : S)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 500000

theorem projected_face (k : ℕ) (z : (low d).cycles (fl x ^ k) (fl y ^ k)) :
    psi hd (symbol k (π.two.map z.val.2.2.2)) = δ.range.mkQ (project B z.val.1) := by
  have hp := π.send_cycle z.property
  rw [map_pow,map_pow,project_left,project_left] at hp
  exact psi_value hd k hp

variable {G : Type} [Group G] (χ : G →* MvPowerSeries Bool B) (b : Bool ⊕ I → G)
  (hb : ∀ j, χ (b (.inl j)) = 1 + X j)

include hb in
theorem symbol_face (h : ∀ u, mu (form (tailRel B χ b) u) = 0)
    (k : ℕ) (z : (low (form (ratio B χ ∘ b))).cycles (fl x ^ k) (fl y ^ k)) :
    psi h (symbol k ((wedges (project B)).map (exteriorPower.map 2 Axes.tail z.val.2.2.2))) =
      (form (tailRel B χ b)).range.mkQ (project B z.val.1) := by
  let π := Axes.drop (project B) (ratio B χ ∘ b) (project_zero B χ b hb)
  exact projected_face (δ:=form (tailRel B χ b)) h π k z

end PlaneDiagonal
end
noncomputable section
namespace Support.Low
open Module
variable {R T P L Q F : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

theorem restriction_image (a : ∀ k : ℕ, K.cycles (x^k) (y^k) → F)
    (ψ : F → (T ⧸ K.d.range)) (value : ∀ k z, ψ (a k z) = K.d.range.mkQ z.val.1)
    (onto : ∀ w, ∃ k z, a k z = w) (z : T ⧸ K.d.range) :
    K.openRestriction x y z = 0 ↔ ∃ w, ψ w = z := by
  rw [openRestriction_kernel]
  constructor
  · rintro ⟨k,h⟩
    have hz := LinearMap.mem_ker.mpr h
    rw [← exact_global] at hz
    obtain ⟨w,rfl⟩ := hz
    obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact ⟨a k t,value k t⟩
  rintro ⟨w,rfl⟩
  obtain ⟨k,t,rfl⟩ := onto w
  refine ⟨k,LinearMap.mem_ker.mp ?_⟩
  rw [← exact_global]
  exact ⟨Submodule.Quotient.mk t,(value k t).symm⟩
end Support.Low
end

noncomputable section
namespace PlaneTorsion
open PrincipalParts Module
open scoped TensorProduct
variable {B V M N : Type} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup M] [Module (MvPowerSeries Bool B) M]
  [AddCommGroup N] [Module (MvPowerSeries Bool B) N]
local notation "A" => MvPowerSeries Bool B
local notation "H" => PrincipalParts.Plane B

theorem ExactSupport.post {C : Submodule B V}
    {ψ : (H ⊗[B] V) →ₗ[A] M} (hψ : ExactSupport C ψ) (f : M ≃ₗ[A] N) :
    ExactSupport C (f.toLinearMap.comp ψ) := by
  have ht (z : N) : z ∈ (f.toLinearMap.comp ψ).range ↔ f.symm z ∈ ψ.range := by
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w,(f.symm_apply_apply _).symm⟩
    rintro ⟨w,hw⟩
    exact ⟨w,f.symm.injective ((f.symm_apply_apply _).trans hw)⟩
  constructor
  · ext z
    change f (ψ z) = 0 ↔ _
    rw [map_eq_zero_iff f f.injective,← LinearMap.mem_ker,hψ.kernel]
  intro n hn z hz
  rw [ht,map_nsmul] at hz
  exact (ht z).mpr (hψ.saturated n hn _ hz)

end PlaneTorsion
end
