module

public import FullPunctured

/-!
Projection in ordinary degree zero is an isomorphism over
the left series ring. Its value is fixed on every tensor numerator.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul Support Module
variable {R S P V : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
  [AddCommGroup V] [Module S V]
local notation "L" => ⋀[R]^2 P
local notation "W" => ⋀[S]^2 V

namespace ComplexMap
variable {f : R →+* S} {d : P →ₗ[R] R} {δ : V →ₗ[S] S} {π : ComplexMap f d δ}


namespace Exact
variable {A : Type} [CommRing A] [Algebra A R] [Algebra A S]
  (H : π.Exact) (q : R →ₐ[A] S) (hq : ∀ t, q t = f t)

include H hq

theorem quotient :
    ∃ u : (R ⧸ d.range) ≃ₗ[A] (S ⧸ δ.range),
      ∀ t, u (d.range.mkQ t) = δ.range.mkQ (f t) := by
  have hker (t : R) : q t ∈ δ.range ↔ t ∈ d.range := by
    rw [hq]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,hu,_⟩ := H.first t x hx
      exact ⟨u,hu⟩
    rintro ⟨x,rfl⟩
    exact ⟨π.one.map x,π.chain x⟩
  let v := (d.range.restrictScalars A).mapQ (δ.range.restrictScalars A) q.toLinearMap
    (fun t ht => (hker t).mpr ht)
  have hi : Function.Injective v := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((hker t).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz))
  have hs : Function.Surjective v := by
    intro z
    obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨t,rfl⟩ := H.onto s
    exact ⟨Submodule.Quotient.mk t,congrArg δ.range.mkQ (hq t)⟩
  exact ⟨LinearEquiv.ofBijective v ⟨hi,hs⟩,fun t => congrArg δ.range.mkQ (hq t)⟩

end Exact
end ComplexMap
end SeriesLocal
end
noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra PlaneKoszul SeriesLocal DiagonalRegular
variable {B : Type} [CommRing B] {I : Type} [Fintype I]
local notation "T" => Full B
local notation "E" => Both Bool B
local notation "A" => MvPowerSeries Bool B

def projectAlg (B : Type) [CommRing B] :
    Full B →ₐ[MvPowerSeries Bool B] Both Bool B :=
  { project B with commutes' := project_left B }

variable [IsNoetherianRing B] {G : Type} [Group G] (χ : G →* MvPowerSeries Bool B)
  (b : Bool ⊕ I → G) (hb : ∀ j, χ (b (.inl j)) = 1 + X j)
local notation "d" => form (ratio B χ ∘ b)
local notation "δ" => form (tailRel B χ b)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 600000

include hb
theorem quotient_equiv :
    ∃ u : (T ⧸ (d).range) ≃ₗ[A] (E ⧸ (δ).range),
      ∀ t, u ((d).range.mkQ t) = (δ).range.mkQ (project B t) :=
  (axially_exact χ b hb).quotient (projectAlg B) (fun _ => rfl)

def ordinary : (T ⧸ (d).range) ≃ₗ[A] (E ⧸ (δ).range) :=
  (quotient_equiv χ b hb).choose

theorem ordinary_mk (t : T) :
    ordinary χ b hb ((d).range.mkQ t) = (δ).range.mkQ (project B t) :=
  (quotient_equiv χ b hb).choose_spec t

end PlaneDiagonal
end
