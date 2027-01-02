module

public import IntegralLines

/-!
# No additive torsion in the line exterior quotient through rank five

The result uses actual line intersections. The final conditional statement
isolates the supported comparison as the remaining input for the tensor.
-/

@[expose] public section

namespace IntegralLines
open LinearMap Module TensorProduct PlaneLines
open scoped TensorProduct
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => ℤ_[p]

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000

section Abstract

variable {B ι : Type} [AddCommGroup B] [Module (PadicInt p) B] [Module.Free (PadicInt p) B]
  [Module.Finite (PadicInt p) B]

theorem one_large (T : ι → Submodule D B)
    (hh : ∀ i j, i ≠ j → 2 ≤ finrank D (T i) → 2 ≤ finrank D (T j) → False)
    (hs : ∀ i, ∃ r : B →ₗ[D] T i, r.comp (T i).subtype = LinearMap.id)
    (x : ⋀[D]^2 B) (hx : p • x ∈ boundaries T) : x ∈ boundaries T := by
  by_cases h : ∃ i, 2 ≤ finrank D (T i)
  · obtain ⟨i,hi⟩ := h
    have hB : boundaries T = line (T i) := by
      refine le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j => line (T j)) i)
      by_cases he : i = j
      · rw [he]
      rw [small (T j) (Nat.le_of_lt_succ (Nat.lt_of_not_ge (hh i j he hi)))]
      exact bot_le
    rw [hB] at hx ⊢
    obtain ⟨r,hr⟩ := hs i
    exact line_saturated _ r hr x hx
  push Not at h
  have hB : boundaries T = ⊥ := by
    exact bot_unique (iSup_le fun i => (small _ (Nat.le_of_lt_succ (h i))).le)
  rw [hB,Submodule.mem_bot] at hx ⊢
  apply smul_right_injective (⋀[D]^2 B) (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : D) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul,smul_zero] using hx

def NoExterior (T : ι → Submodule D B) : Prop :=
  ∀ z ∈ AddCommGroup.torsion ((⋀[D]^2 B) ⧸ boundaries T), z = 0

theorem free_quotient (T : ι → Submodule D B)
    (hh : ∀ i j, i ≠ j → 2 ≤ finrank D (T i) → 2 ≤ finrank D (T j) → False)
    (hs : ∀ i, ∃ r : B →ₗ[D] T i, r.comp (T i).subtype = LinearMap.id) :
    NoExterior T := by
  apply PlaneSupport.no_torsion (p := p)
  intro a b he
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective (boundaries T) (a-b)
  apply sub_eq_zero.mp
  rw [← hx,Submodule.Quotient.mk_eq_zero]
  apply one_large T hh hs
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change p • a = p • b at he
  rw [Submodule.Quotient.mk_smul,hx,smul_sub,he,sub_self]

omit [Module.Free (PadicInt p) B] in
theorem torsion_vanish {F E T N : Type} [AddCommGroup F] [AddCommGroup E]
    [AddCommGroup T] [AddCommGroup N] [Module D N]
    (S : ι → Submodule D B) (data : Data S F E T N) (h : NoExterior S)
    (x : T) (hx : x ∈ AddCommGroup.torsion T) : x = 0 := by
  obtain ⟨e⟩ := PlaneLines.formula S data
  obtain ⟨z,hz⟩ := e.surjective ⟨x,hx⟩
  have h₀ : z = 0 := Finsupp.ext (fun i => Subtype.ext (h _ (z i).property))
  rw [h₀,map_zero] at hz
  exact congrArg Subtype.val hz.symm

end Abstract


variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
variable (u : M →ₗ[ℤ] (ℤ_[p] × ℤ_[p]))

/-- For the actual line intersections in Definition 3.1, the exterior-square
quotient has no additive torsion through rank five. Density is unnecessary. -/
theorem rank_five_exterior (hu : Function.Injective u) (hm : finrank ℤ M ≤ 5) :
    NoExterior (B := ↥(V u)) (W u) := by
  have hF : Module.Free D (V u) := Module.free_of_finite_type_torsion_free' (R := D) (M := ↥(V u))
  have hM : Module.Finite D (V u) := inferInstance
  exact @free_quotient p hp ↥(V u) (Lines p) (V u).addCommGroup (V u).module hF hM
    (W u) (unique_large u hu hm) (split_W u)

/-- Once the supported comparison is available, the threshold has no extra
rank or splitting hypotheses. This does not construct the comparison. -/
theorem rank_five_with_data {F E T N : Type} [AddCommGroup F] [AddCommGroup E]
    [AddCommGroup T] [AddCommGroup N] [Module D N]
    (hu : Function.Injective u) (hm : finrank ℤ M ≤ 5)
    (data : Data (V := ↥(V u)) (W u) F E T N)
    (x : T) (hx : x ∈ AddCommGroup.torsion T) : x = 0 := by
  have hM : Module.Finite D (V u) := inferInstance
  exact @torsion_vanish p hp ↥(V u) (Lines p) (V u).addCommGroup (V u).module hM
    F E T N _ _ _ _ _ (W u) data (rank_five_exterior u hu hm) x hx

end
end IntegralLines
