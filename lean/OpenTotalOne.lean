module

public import OpenTotal

/-!
First homology of the two-open complex. The quotient of cycles on
the actual localizations is isomorphic to the numerator direct limit.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

abbrev ChartCycles := (K.openDifferential x y).ker
abbrev ChartBounds := (K.upper.openDifferential x y).range.comap (K.ChartCycles x y).subtype
abbrev ChartOne := K.ChartCycles x y ⧸ K.ChartBounds x y

theorem near_iff_zero (i : ℕ) (z : P × P × L) :
    z ∈ K.near x y 0 i ↔ K.diff x y i z = 0 := by
  simp [near_iff]

theorem fraction_one (i : ℕ) (z : K.near x y 0 i) :
    chartAt x y i z.val ∈ K.ChartCycles x y := by
  rw [ChartCycles,LinearMap.mem_ker,open_at,(K.near_iff_zero _ _ _ _).mp z.property,map_zero]

def chartOneAt (i : ℕ) : K.near x y 0 i →ₗ[R] K.ChartCycles x y :=
  ((chartAt x y i).comp (K.near x y 0 i).subtype).codRestrict _ (K.fraction_one x y i)

theorem chart_one_exhaust (z : K.ChartCycles x y) :
    ∃ i, ∃ w : K.near x y 0 i, K.chartOneAt x y i w = z := by
  obtain ⟨i,_,v,hv⟩ := Charts.exhaust x y z.val 0
  have he : K.openDifferential x y z.val = 0 := z.property
  rw [hv,open_at,← map_zero (chartAt x y i)] at he
  obtain ⟨k,hk⟩ := clear_chart x y he
  rw [map_zero,← diff_shift] at hk
  refine ⟨i+k,⟨_,(K.near_iff_zero _ _ _ _).mpr hk⟩,Subtype.ext ?_⟩
  exact (later x y i k v).trans hv.symm

theorem chart_one_bounds (i : ℕ) (z : K.near x y 0 i)
    (hz : z ∈ K.relations x y 0 i) : K.chartOneAt x y i z ∈ K.ChartBounds x y := by
  have h : z.val ∈ K.discarded x y 0 i := hz
  obtain ⟨_,⟨w,rfl⟩,_,⟨v,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  rw [LinearMap.lsmul_apply,zero_smul,add_zero] at e
  exact ⟨chartAt x y i w,(K.upper.open_at x y i w).trans (congrArg (chartAt x y i) e)⟩

def quotientOneAt (i : ℕ) : K.HOne x y 0 i →ₗ[R] K.ChartOne x y :=
  Submodule.mapQ _ _ (K.chartOneAt x y i) (fun z => K.chart_one_bounds x y i z)

def oneFractions : K.OpenOne x y 0 →ₗ[R] K.ChartOne x y :=
  Module.DirectLimit.lift R ℕ _ _ (K.quotientOneAt x y) (by
    intro i j h z
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [pushOne_mk]
    exact congrArg (fun t => Submodule.Quotient.mk (p:=K.ChartBounds x y) t)
      (show K.chartOneAt x y j (K.moveOne x y 0 i j h w) = K.chartOneAt x y i w from
        Subtype.ext (later_of_le x y h w.val)))

theorem one_value (i : ℕ) (z : K.near x y 0 i) :
    K.oneFractions x y (K.oneAt x y 0 i (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk (K.chartOneAt x y i z) := by
  unfold oneFractions oneAt
  rw [Module.DirectLimit.lift_of]
  rfl

theorem one_injective : Function.Injective (K.oneFractions x y) := by
  let := Module.addCommMonoidToAddCommGroup R (M:=K.OpenOne x y 0)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨i,z,rfl⟩ := K.one_rep x y 0 v
  rw [one_value,Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨k,hk⟩ := (K.upper.open_image x y i z.val).mp hv
  let h : i ≤ i+k := Nat.le_add_right _ _
  have he : K.moveOne x y 0 i (i+k) h z ∈ K.relations x y 0 (i+k) := by
    change Support.shift x y (i+k-i) z.val ∈ K.discarded x y 0 (i+k)
    rw [Nat.add_sub_cancel_left]
    exact Submodule.mem_sup_left hk
  rw [← K.one_same x y 0 i (i+k) h z,(Submodule.Quotient.mk_eq_zero _).mpr he,map_zero]

theorem one_surjective : Function.Surjective (K.oneFractions x y) := by
  intro z
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨i,t,rfl⟩ := K.chart_one_exhaust x y v
  exact ⟨_,K.one_value x y i t⟩

def oneEquiv : K.OpenOne x y 0 ≃ₗ[R] K.ChartOne x y :=
  LinearEquiv.ofBijective _ ⟨K.one_injective x y,K.one_surjective x y⟩

end Support.Low
end
