module

public import OpenTotalOne

/-!
Degree-zero homology on the punctured plane in localized
coordinates, with no torsion or regularity assumptions.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

def under : Low R (Fin 0 → R) T P L where
  d := 0
  b := K.d
  c := K.b
  db _ := rfl
  bc := K.db

abbrev ChartZero := K.under.ChartOne x y

theorem under_cycle (i : ℕ) (z : T × T × P) :
    z ∈ K.ZeroCycles x y i ↔ K.under.diff x y i z = 0 := by
  change K.d z.2.2 = _ ↔ _
  simp only [diff_apply,under,LinearMap.zero_apply,Prod.mk_eq_zero,sub_eq_zero,true_and]
  exact eq_comm

def chartZeroAt (i : ℕ) : K.ZeroCycles x y i →ₗ[R] K.under.ChartCycles x y :=
  ((chartAt x y i).comp (K.ZeroCycles x y i).subtype).codRestrict _ (by
    intro z
    exact K.under.fraction_one x y i
      ⟨z.val,(K.under.near_iff_zero _ _ _ _).mpr ((K.under_cycle x y i _).mp z.property)⟩)

def quotientZeroAt (i : ℕ) : K.HZero x y i →ₗ[R] K.ChartZero x y :=
  Submodule.mapQ _ _ (K.chartZeroAt x y i) (by
    rintro _ ⟨w,rfl⟩
    exact ⟨chartAt x y i w,K.open_at x y i w⟩)

def zeroFractions : K.OpenZero x y →ₗ[R] K.ChartZero x y :=
  Module.DirectLimit.lift R ℕ _ _ (K.quotientZeroAt x y) (by
    intro i j h z
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [pushZero_mk]
    exact congrArg (fun t => Submodule.Quotient.mk (p:=K.under.ChartBounds x y) t)
      (show K.chartZeroAt x y j (K.moveZero x y i j h w) = K.chartZeroAt x y i w from
        Subtype.ext (later_of_le x y h w.val)))

theorem zero_value (i : ℕ) (z : K.ZeroCycles x y i) :
    K.zeroFractions x y (K.zeroAt x y i (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk (K.chartZeroAt x y i z) := by
  unfold zeroFractions zeroAt
  rw [Module.DirectLimit.lift_of]
  rfl

theorem zero_injective : Function.Injective (K.zeroFractions x y) := by
  let := Module.addCommMonoidToAddCommGroup R (M:=K.OpenZero x y)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨i,t,rfl⟩ := Module.DirectLimit.exists_of v
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  change K.zeroFractions x y (K.zeroAt x y i (Submodule.Quotient.mk z)) = 0 at hv
  rw [zero_value,Submodule.Quotient.mk_eq_zero] at hv
  exact (K.zeroAt_zero x y i z).mpr ((K.open_image x y i z.val).mp hv)

theorem zero_surjective : Function.Surjective (K.zeroFractions x y) := by
  intro z
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨i,t,rfl⟩ := K.under.chart_one_exhaust x y v
  let w : K.ZeroCycles x y i := ⟨t.val,(K.under_cycle x y i _).mpr
    ((K.under.near_iff_zero _ _ _ _).mp t.property)⟩
  exact ⟨_,K.zero_value x y i w⟩

def zeroEquiv : K.OpenZero x y ≃ₗ[R] K.ChartZero x y :=
  LinearEquiv.ofBijective _ ⟨K.zero_injective x y,K.zero_surjective x y⟩

end Support.Low
end
