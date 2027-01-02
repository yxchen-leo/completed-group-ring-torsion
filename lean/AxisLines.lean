module

public import AxisQuotient
public import PlaneRecovery

/-!
Identify the wedge relations with the images of the exterior powers of
the two coordinate submodules. The final transport to a target still
requires the explicit comparison hypotheses of PlaneLines.Data.
-/

@[expose] public section
noncomputable section
namespace AxisWedges
open Module AddCommGroup PairFactors PlaneLines
variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
local notation "D" => PadicInt p
local notation "V" => ((Fin n → D) × (Fin n → D))
local notation "E" => (⋀[D]^2 V)
local notation "I" => Pairs n
local notation "C" => (I → D)

theorem line_eq (v : Fin n → V) :
    line (Submodule.span D (Set.range v)) =
      Submodule.span D (Set.range fun q : I => wedge p (v q.val.1) (v q.val.2)) := by
  rw [line,exteriorPower.ιMulti_family_span]
  congr 1
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    let e : Fin 2 ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
    refine ⟨⟨(e 0,e 1),e.strictMono (by decide)⟩,?_⟩
    change exteriorPower.ιMulti D 2 ![v (e 0),v (e 1)] = exteriorPower.ιMulti D 2 (v ∘ e)
    congr 1
    funext i
    fin_cases i <;> rfl
  rintro ⟨q,rfl⟩
  let e : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono ![q.val.1,q.val.2] (by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact q.property)
  refine ⟨Set.powersetCard.ofFinEmbEquiv e,?_⟩
  rw [exteriorPower.ιMulti_family,Equiv.symm_apply_apply]
  change _ = exteriorPower.ιMulti D 2 ![v q.val.1,v q.val.2]
  congr 1
  funext i
  fin_cases i <;> rfl

def axisH : Submodule D V := Submodule.span D (Set.range (U p))
def axisV (a : Fin n → ℕ) : Submodule D V :=
  Submodule.span D (Set.range fun i => (p:D)^(a i) • Z p i - U p i)

theorem rel_eq (a : Fin n → ℕ) :
    rel p a = line (axisH p) ⊔ line (axisV p a) := by
  rw [rel,Submodule.span_union,axisH,axisV,line_eq,line_eq]
  rfl

variable {ι : Type}

/-- Only two specified axes contribute when all other line spaces have
rank at most one. No finiteness of the index set of lines is assumed. -/
theorem boundaries_eq (a : Fin n → ℕ) (W : ι → Submodule D V) (i j : ι)
    (h : W i = axisH p) (v : W j = axisV p a)
    (other : ∀ k, k ≠ i → k ≠ j → finrank D (W k) ≤ 1) :
    boundaries W = rel p a := by
  rw [rel_eq,← h,← v,boundaries]
  apply le_antisymm
  · refine iSup_le fun k => ?_
    by_cases hi : k = i
    · rw [hi]; exact le_sup_left
    by_cases hj : k = j
    · rw [hj]; exact le_sup_right
    rw [small _ (other k hi hj)]
    exact bot_le
  exact sup_le (le_iSup (fun k => line (W k)) i) (le_iSup (fun k => line (W k)) j)

theorem axes_torsion (a : Fin n → ℕ) :
    Nonempty (((q : I) → ZMod (p ^ min (a q.val.1) (a q.val.2))) ≃+
      torsion (E ⧸ (line (axisH p) ⊔ line (axisV p a)))) := by
  rw [← rel_eq]
  exact elementary p a

variable {F G M N : Type} [AddCommGroup F] [AddCommGroup G]
  [AddCommGroup M] [AddCommGroup N] [Module (PadicInt p) N]

/-- This last step requires the actual comparison data for the given target.
The coordinate and rank hypotheses are separate from these data. -/
theorem formula_with_data (a : Fin n → ℕ) (W : ι → Submodule D V) (i j : ι)
    (h : W i = axisH p) (v : W j = axisV p a)
    (other : ∀ k, k ≠ i → k ≠ j → finrank D (W k) ≤ 1)
    (data : Data W F G M N) :
    Nonempty (((ℕ × ℕ) →₀ ((q : I) → ZMod (p ^ min (a q.val.1) (a q.val.2)))) ≃+
      torsion M) := by
  have hf := PlaneLines.formula W data
  rw [boundaries_eq p a W i j h v other] at hf
  obtain ⟨e⟩ := elementary p a
  obtain ⟨f'⟩ := hf
  exact ⟨(Finsupp.mapRange.addEquiv e).trans f'⟩

end AxisWedges
