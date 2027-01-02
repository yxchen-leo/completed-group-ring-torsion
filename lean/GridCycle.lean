module

public import KoszulLow

/-!
An explicit supported cycle for the entries of the integral grid in Section 2.
This computation is in the unquotiented ring, with the mixed rows rescaled
by their vertical ratios. No regularity or cancellation is needed here.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open PlaneKoszul

variable {E P : Type} [CommRing E] [AddCommGroup P] [Module E P]

/-- The primitive exterior vector, in terms of horizontal and mixed generators. -/
def primitiveTop (m : E) (H₁ H₂ S₁ S₂ : P) :=
  wed E S₂ H₁ - wed E S₁ H₂ + m • wed E S₁ S₂

/-- The lower face of the augmented cycle, before passing to the quotient. -/
def gridEntry (q B₁ B₂ C₁ C₂ g₁ g₂ : E) :=
  q * (B₁^2 * C₂ * g₁ - B₂^2 * C₁ * g₂)

set_option maxHeartbeats 450000 in
theorem grid_cycle (d : P →ₗ[E] E) (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (H₁ H₂ S₁ S₂ : P)
    (h₁ : d H₁ = q * B₁ * (m + q * B₁ * g₁))
    (h₂ : d H₂ = q * B₂ * (m + q * B₂ * g₂))
    (s₁ : d S₁ = q * B₁ - v * C₁)
    (s₂ : d S₂ = q * B₂ - v * C₂) :
    ∃ u z, (low d).Cycle q v (gridEntry q B₁ B₂ C₁ C₂ g₁ g₂) u z
      (primitiveTop m H₁ H₂ S₁ S₂) := by
  refine ⟨C₂ • (H₁ - m • S₁) - C₁ • (H₂ - m • S₂),
    B₂ • H₁ - B₁ • H₂ - (q * B₁^2 * g₁) • S₂ + (q * B₂^2 * g₂) • S₁,
    ?_,?_,?_⟩
  · simp only [low,gridEntry,map_sub,map_smul,smul_eq_mul,h₁,h₂,s₁,s₂]
    ring
  · simp only [low,gridEntry,map_sub,map_add,map_smul,smul_eq_mul,h₁,h₂,s₁,s₂]
    ring
  simp only [low,primitiveTop,map_add,map_sub,map_smul,wedge,h₁,h₂,s₁,s₂]
  module

end PowerPlane
end
