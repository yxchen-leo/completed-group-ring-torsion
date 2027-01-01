module

public import ExteriorLines

/-!
A conditional comparison theorem combining integral recovery, exterior squares
and the rank threshold. Data lists every input from the geometry.
-/

@[expose] public section

namespace PlaneLines
open Module AddCommGroup
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
variable {V ι F E M N : Type} [AddCommGroup V] [Module (PadicInt p) V]
  [Module.Free (PadicInt p) V] [Module.Finite (PadicInt p) V]
  [AddCommGroup F] [AddCommGroup E] [AddCommGroup M] [AddCommGroup N] [Module (PadicInt p) N]
local notation "L" => (⋀[D]^2 V)

/-- Input data for the comparison with the two-open complex. The two
boundary conditions concern integral relations and finite reductions
respectively. The target M need not be separated. -/
structure Data (W : ι → Submodule D V) (F E M N : Type)
    [AddCommGroup F] [AddCommGroup E] [AddCommGroup M] [AddCommGroup N] where
  ψ : ((ℕ × ℕ) →₀ L) →+ M
  ρ : M →+ N
  d : F →+ E
  π : E →+ N
  kills : ∀ x, (∀ i, x i ∈ boundaries W) → ψ x = 0
  reductions : ∀ x, ψ x = 0 → ∀ i, ∀ a : ℕ, 0 < a →
       ∃ y, x i - (p^a : ℕ) • y ∈ boundaries W
  exactAtM : ∀ z, ρ z = 0 → ∃ y, ψ y = z
  onto : Function.Surjective π
  exactAtE : ∀ x, π x = 0 ↔ ∃ y, d y = x
  regular : Function.Injective (fun x : E => p • x)
  lifts : ∀ y, (∃ x, d y = p • x) → ∃ z t, d z = 0 ∧ y = z + p • t

omit [Module.Free (PadicInt p) V] in
theorem formula (W : ι → Submodule D V) (data : Data W F E M N) :
    Nonempty (((ℕ × ℕ) →₀ torsion (L ⧸ boundaries W)) ≃+ torsion M) :=
  PlaneSupport.recover _ data.ψ data.ρ data.kills data.reductions data.exactAtM
    (PlaneSupport.lift_cycles _ data.π data.onto data.exactAtE data.regular data.lifts)

theorem threshold {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module.Finite ℚ Q]
    (U : ι → Submodule ℚ Q) (W : ι → Submodule D V) (data : Data W F E M N)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hW : ∀ i, finrank D (W i) ≤ finrank ℚ (U i) - 1)
    (hs : ∀ i, ∃ r : V →ₗ[D] W i, r.comp (W i).subtype = LinearMap.id)
    (z : M) (hz : z ∈ torsion M) (hne : z ≠ 0) : 6 ≤ finrank ℚ Q := by
  by_contra! h
  obtain ⟨e⟩ := formula W data
  obtain ⟨v,hv⟩ := e.surjective ⟨z,hz⟩
  have hv₀ : v = 0 := by
    apply Finsupp.ext
    intro i
    exact Subtype.ext (rank_five_quotient U W hd hW hs (by omega) _ (v i).property)
  rw [hv₀,map_zero] at hv
  exact hne (congrArg Subtype.val hv.symm)
end PlaneLines
