module

public import PlaneSupport
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
The exterior-square calculation at the rank threshold. The hypotheses describe
the rational spans and integral splittings of the line submodules.
-/

@[expose] public section

namespace PlaneLines
open Module
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
variable {V ι : Type} [AddCommGroup V] [Module (PadicInt p) V]
  [Module.Free (PadicInt p) V] [Module.Finite (PadicInt p) V]

noncomputable def line (W : Submodule D V) : Submodule D (⋀[D]^2 V) :=
  LinearMap.range (exteriorPower.map 2 W.subtype)

noncomputable def boundaries (W : ι → Submodule D V) : Submodule D (⋀[D]^2 V) :=
  ⨆ i, line (W i)

theorem small (W : Submodule D V) (h : finrank D W ≤ 1) : line W = ⊥ := by
  have h₀ : finrank D (⋀[D]^2 W) = 0 := by
    rw [exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt (by omega)]
  have := (Module.finrank_eq_zero_iff_of_free D (⋀[D]^2 W)).mp h₀
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0,map_zero]
  rfl

omit [Module.Finite (PadicInt p) V] in
theorem line_saturated (W : Submodule D V) (r : V →ₗ[D] W)
    (hr : r.comp W.subtype = LinearMap.id) (x : ⋀[D]^2 V)
    (h : p • x ∈ line W) : x ∈ line W := by
  obtain ⟨y,hy⟩ := h
  have hh := congrArg (exteriorPower.map 2 r) hy
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,hr,exteriorPower.map_id,
    LinearMap.id_apply,map_nsmul] at hh
  rw [hh,map_nsmul] at hy
  refine ⟨exteriorPower.map 2 r x,?_⟩
  apply smul_right_injective (⋀[D]^2 V) (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : D) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul] using hy

variable {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module.Finite ℚ Q]

/-- The rational line spans are disjoint. Their dimensions bound the number
of nonzero exterior squares. The retractions express splitting over D. -/
theorem rank_five (U : ι → Submodule ℚ Q) (W : ι → Submodule D V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hW : ∀ i, finrank D (W i) ≤ finrank ℚ (U i) - 1)
    (hs : ∀ i, ∃ r : V →ₗ[D] W i, r.comp (W i).subtype = LinearMap.id)
    (hQ : finrank ℚ Q ≤ 5) (x : ⋀[D]^2 V) (hx : p • x ∈ boundaries W) :
    x ∈ boundaries W := by
  by_cases h : ∃ i, 2 ≤ finrank D (W i)
  · obtain ⟨i,hi⟩ := h
    have hB : boundaries W = line (W i) := by
      refine le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j => line (W j)) i)
      by_cases he : i = j
      · rw [he]
      have hh := (U i).finrank_sup_add_finrank_inf_eq (U j)
      rw [(hd i j he).eq_bot,finrank_bot] at hh
      have hl := (U i ⊔ U j).finrank_le
      have hi' := hW i
      have hj' := hW j
      rw [small (W j) (by omega)]
      exact bot_le
    rw [hB] at hx ⊢
    obtain ⟨r,hr⟩ := hs i
    exact line_saturated _ r hr x hx
  push Not at h
  have hB : boundaries W = ⊥ := by
    exact bot_unique (iSup_le fun i => (small _ (Nat.le_of_lt_succ (h i))).le)
  rw [hB,Submodule.mem_bot] at hx ⊢
  apply smul_right_injective (⋀[D]^2 V) (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : D) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul,smul_zero] using hx

theorem rank_five_quotient (U : ι → Submodule ℚ Q) (W : ι → Submodule D V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hW : ∀ i, finrank D (W i) ≤ finrank ℚ (U i) - 1)
    (hs : ∀ i, ∃ r : V →ₗ[D] W i, r.comp (W i).subtype = LinearMap.id)
    (hQ : finrank ℚ Q ≤ 5) :
    ∀ z ∈ AddCommGroup.torsion ((⋀[D]^2 V) ⧸ boundaries W), z = 0 := by
  apply PlaneSupport.no_torsion (p := p)
  intro a b he
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective (boundaries W) (a-b)
  apply sub_eq_zero.mp
  rw [← hx,Submodule.Quotient.mk_eq_zero]
  apply rank_five U W hd hW hs hQ
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change p • a = p • b at he
  rw [Submodule.Quotient.mk_smul,hx,smul_sub,he,sub_self]
end PlaneLines
