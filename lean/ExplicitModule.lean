module

public import CyclicCoefficients
public import ExplicitFamily

/-!
When the given basis already contains the two coordinate axes there
is no change in the Iwasawa variables. In rank six this identifies the
full torsion, over the left ring, with the indicated quotient of H².
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open IntegralLines PlaneAlgebra PlaneTorsion AllOrders Module

variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [AddCommGroup G]
  (u : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  [Fintype I]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "Γ" => subgroup u

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 340000

theorem represents_image : Represents Γ u AlgEquiv.refl := by
  constructor
  · intro g
    exact char_in Γ ((covers_image u (.ofAdd (u g))).mpr ⟨g,rfl⟩)
  intro y hy
  obtain ⟨x,hx⟩ := (covers_image u y).mp hy
  refine ⟨x,?_⟩
  change char (.ofAdd (u x)) = _
  rw [hx]; rfl

theorem given_axes (hu : Function.Injective u) (hb : ∀ i, u (b (.inl i)) = coordAxis p i) :
    let _ := RingHom.toAlgebra (R := A) (S := M Γ) (ringL Γ)
    TorsionFormula u (M Γ) := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ AlgEquiv.refl)
  have hg := linear_presentation Γ u b _ (represents_image u) hb
  dsimp only [tailLetters] at hg
  let g := Classical.choice hg
  have hs := model_support u b hu hb
  have hx := PlaneSupported.move u g.symm hs
  have hz := PlaneSupported.formula' u hx
  exact hz

end PlaneDiagonal
end

noncomputable section
namespace PowerPlane
open AllOrders PlaneAlgebra PlaneDiagonal PlaneTorsion

variable {p : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (k : ℕ)
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)
local notation "Γ" => group t (same k)
local notation "u" => embed t (same k)
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 380000

theorem rank_six_module (h : Independent t 2) :
    let _ := RingHom.toAlgebra (R := S) («S» := M Γ) (ringL Γ)
    Nonempty ((H ⧸ PrincipalParts.multiples p k) ≃ₗ[S] tor S (M Γ)) := by
  let _ := RingHom.toAlgebra (R := S) («S» := M Γ) (ringL Γ)
  have hf := given_axes u (basis 2) (embed_injective t _ h) (axes t _)
  dsimp only [TorsionFormula] at hf
  let f := Classical.choice hf
  let b := Classical.choice (finite_factors t (same k) h)
  let g : ZMod (p^k) ≃+ ↥(tor D (invariant u)) := (pairFactor p k).trans b
  let q := PrincipalParts.cyclic_equiv (p := p) (F := ↥(tor D (invariant u))) g
  exact ⟨q.trans f⟩

end PowerPlane
end
