module

public import GroupEquations
public import LineGeometry

/-!
Presentation of the original balanced tensor after a change of
coordinates. The two ring maps are preserved separately, in particular
the equivalence is linear for the actual left factor.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open AllOrders PlaneAlgebra RingBalance Module MvPowerSeries

variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [AddCommGroup G]
  (Γ : Subgroup (Plane p)) (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
  (b : Basis (Bool ⊕ I) ℤ G)

local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "x" => Multiplicative.ofAdd
local notation "χ" => letters e

/-- An integral change of variables identifying the indicated characters
with precisely the group elements of the original subgroup. -/
def Represents (q : A ≃ₐ[D] A) : Prop :=
  (∀ g : G, q (χ (x g)) ∈ groupPolys Γ) ∧
  ∀ y ∈ Γ, ∃ g : G, q (χ (x g)) = char y

theorem agree_letters {J : Type} (b : Basis J ℤ G) {T : Type} [CommRing T] (l r : Multiplicative G →* T)
    (h : ∀ i, l (x (b i)) = r (x (b i))) (g : G) : l (x g) = r (x g) := by
  suffices he : l.toHomUnits (x g) = r.toHomUnits (x g) from congrArg Units.val he
  have hg : g ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
  induction hg using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact Units.ext (h i)
  | zero => rw [ofAdd_zero,map_one,map_one]
  | add a c _ _ ha hc => rw [ofAdd_add,map_mul,map_mul,ha,hc]
  | smul n a _ ha => rw [ofAdd_zsmul,map_zpow,map_zpow,ha]

def tailLetters := Set.range ((Multiplicative.ofAdd ∘ b) ∘ Sum.inr)

variable (q : MvPowerSeries Bool (PadicInt p) ≃ₐ[PadicInt p] MvPowerSeries Bool (PadicInt p))

theorem agreement {T : Type} [CommRing T] (l r : A →+* T)
    (hq : Represents Γ e q) (hb : ∀ i, e (b (.inl i)) = coordAxis p i) :
    Agree l r (q ⁻¹' groupPolys Γ) ↔ Agree l r (polys D ∪ χ '' tailLetters b) := by
  have hc (a : D) : q (C a) = C a := q.commutes a
  constructor
  · intro h t ht
    rcases ht with ht|⟨g,_,rfl⟩
    · refine (axes_polys l r).mpr ?_ t ht
      rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
      · exact h _ (show q (C a) ∈ groupPolys Γ from (hc a).symm ▸ scalar_in Γ a)
      have he := h (χ (x (b (.inl i)))) (hq.1 _)
      rwa [axes_letters e b hb] at he
    exact h _ (hq.1 g.toAdd)
  intro h z hz
  have hh := (axes_polys l r).mp (fun a ha => h a (Or.inl ha))
  let L := l.comp q.symm.toRingEquiv.toRingHom
  let R := r.comp q.symm.toRingEquiv.toRingHom
  have he : Agree L R (groupPolys Γ) := by
    refine agree_group Γ L R ?_ ?_
    · intro a
      change l (q.symm (C a)) = r (q.symm (C a))
      rw [show q.symm (C a) = C a from q.symm_apply_eq.mpr (hc a).symm]
      exact hh _ (Or.inl (Set.mem_range_self _))
    intro y hy
    obtain ⟨g,hg⟩ := hq.2 y hy
    change l (q.symm (char y)) = r (q.symm (char y))
    rw [← hg,q.symm_apply_apply]
    refine agree_letters b (l.toMonoidHom.comp χ) (r.toMonoidHom.comp χ) ?_ g
    rintro (i|j)
    · change l (χ (x (b (.inl i)))) = r (χ (x (b (.inl i))))
      rw [axes_letters e b hb]
      exact hh _ (Or.inr (Set.mem_range_self i))
    exact h _ (Or.inr ⟨_,Set.mem_range_self j,rfl⟩)
  have h' := he (q z) hz
  change l (q.symm (q z)) = r (q.symm (q z)) at h'
  rwa [q.symm_apply_apply] at h'

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
attribute [local instance 2000] AllOrders.tensorCommRing
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000

def leftAction : A →+* M Γ := (ringL Γ).comp q.toRingEquiv.toRingHom

theorem presentation_equiv (hq : Represents Γ e q)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) :
    ∃ u : M Γ ≃+* Model χ (tailLetters b),
      (∀ a, u (leftAction Γ q a) = inL χ (tailLetters b) a) ∧
      (∀ a, u (ringR Γ (q a)) = inR χ (tailLetters b) a) := by
  have h := (literal Γ).rename q.toRingEquiv
  have h' := h.change ((agreement Γ e b q _ _ hq hb).mp h.same)
    (fun a c => (agreement Γ e b q a c hq hb).mpr)
  exact h'.equiv (equation_present χ (tailLetters b))

theorem linear_presentation (hq : Represents Γ e q)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) :
    let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ q)
    Nonempty (M Γ ≃ₗ[A] Model χ (tailLetters b)) := by
  let _ := RingHom.toAlgebra (R := A) (S := M Γ) (leftAction Γ q)
  obtain ⟨u,hu,_⟩ := presentation_equiv Γ e b q hq hb
  exact ⟨(AlgEquiv.ofRingEquiv (R := A) (f := u) hu).toLinearEquiv⟩

end PlaneDiagonal
end
