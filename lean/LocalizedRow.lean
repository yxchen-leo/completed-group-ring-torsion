module

public import OpenTotalZero
public import TotalIsomorphism
public import SupportSequence

/-!
The exact row on actual localizations with all four arrows specified.
In particular the connecting map inserts zero at the bottom and
negates the overlap term, with the stated total differential.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

theorem transfer_exact {M N V M' N' V' : Type} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid V] [AddCommMonoid M'] [AddCommMonoid N'] [AddCommMonoid V']
    [Module R M] [Module R N] [Module R V] [Module R M'] [Module R N'] [Module R V']
    (a : M ≃ₗ[R] M') (b : N ≃ₗ[R] N') (c : V ≃ₗ[R] V')
    (u : M →ₗ[R] N) (v : N →ₗ[R] V) (h : Function.Exact u v) :
    Function.Exact (b.toLinearMap.comp (u.comp a.symm.toLinearMap))
      (c.toLinearMap.comp (v.comp b.symm.toLinearMap)) := by
  intro z
  change c (v (b.symm z)) = 0 ↔ ∃ y, b (u (a.symm y)) = z
  rw [map_eq_zero_iff _ c.injective,h]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨a y,by rw [a.symm_apply_apply,hy,b.apply_symm_apply]⟩
  rintro ⟨y,hy⟩
  exact ⟨a.symm y,by rw [← hy,b.symm_apply_apply]⟩

def chartFirst : K.First →ₗ[R] K.ChartOne x y :=
  (K.oneEquiv x y).toLinearMap.comp (K.restrictOne x y)

def chartConnect : K.ChartOne x y →ₗ[R] K.Total x y :=
  (K.totalEquiv x y R).toLinearMap.comp ((K.connect x y).comp (K.oneEquiv x y).symm.toLinearMap)

def chartBottom : K.Total x y →ₗ[R] (T ⧸ K.d.range) :=
  (K.bottom x y).comp (K.totalEquiv x y R).symm.toLinearMap

def chartLast : (T ⧸ K.d.range) →ₗ[R] K.ChartZero x y :=
  (K.zeroEquiv x y).toLinearMap.comp (K.openRestriction x y)

theorem chart_row :
    Function.Exact (K.chartFirst x y) (K.chartConnect x y) ∧
    Function.Exact (K.chartConnect x y) (K.chartBottom x y) ∧
    Function.Exact (K.chartBottom x y) (K.chartLast x y) := by
  obtain ⟨h₁,h₂,h₃⟩ := K.support_row x y
  exact ⟨transfer_exact (LinearEquiv.refl R _) (K.oneEquiv x y) (K.totalEquiv x y R)
      (K.restrictOne x y) (K.connect x y) h₁,
    transfer_exact (K.oneEquiv x y) (K.totalEquiv x y R) (LinearEquiv.refl R _)
      (K.connect x y) (K.bottom x y) h₂,
    transfer_exact (K.totalEquiv x y R) (LinearEquiv.refl R _) (K.zeroEquiv x y)
      (K.bottom x y) (K.openRestriction x y) h₃⟩

theorem chart_bottom (z : K.totalCycles x y) :
    K.chartBottom x y (Submodule.Quotient.mk z) = Submodule.Quotient.mk z.val.1 := by
  obtain ⟨i,t,rfl⟩ := K.total_rep x y z
  have he : K.totalEquiv x y R (K.localAt x y i (Submodule.Quotient.mk t)) =
      Submodule.Quotient.mk (K.numerator x y i t) := K.fractions_value x y R i t
  rw [chartBottom,← he,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,bottom_local]
  rfl

theorem chart_connect (z : K.ChartCycles x y) (t : K.totalCycles x y)
    (ht : t.val = (0,z.val.1,z.val.2.1,-z.val.2.2)) :
    K.chartConnect x y (Submodule.Quotient.mk z) = Submodule.Quotient.mk t := by
  obtain ⟨i,w,rfl⟩ := K.chart_one_exhaust x y z
  have he : K.oneEquiv x y (K.oneAt x y 0 i (Submodule.Quotient.mk w)) =
      Submodule.Quotient.mk (K.chartOneAt x y i w) := K.one_value x y i w
  have hh : t = K.numerator x y i (K.zeroFace x y i w) := Subtype.ext ht
  rw [chartConnect,← he,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,connect_value,boundaryAt_mk,hh]
  exact K.fractions_value x y R i (K.zeroFace x y i w)

def insertCycle (z : K.ChartCycles x y) : K.totalCycles x y :=
  ⟨(0,z.val.1,z.val.2.1,-z.val.2.2),by
    have h : K.openDifferential x y z.val = 0 := z.property
    simp only [openDifferential,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,sub_eq_zero] at h
    change K.TotalCycle x y _ _ _ _
    rw [TotalCycle,map_zero,map_zero,map_neg,neg_neg]
    exact ⟨h.1,h.2.1,h.2.2.symm⟩⟩

theorem chart_insert (z : K.ChartCycles x y) :
    K.chartConnect x y (Submodule.Quotient.mk z) = Submodule.Quotient.mk (K.insertCycle x y z) :=
  K.chart_connect x y z _ rfl

theorem chart_first (z : K.d.ker) :
    ∃ t : K.ChartCycles x y, t.val = (base x z.val,base y z.val,0) ∧
      K.chartFirst x y (Submodule.Quotient.mk z) = Submodule.Quotient.mk t := by
  refine ⟨K.chartOneAt x y 0 (K.enter x y 0 z),?_,K.one_value x y 0 _⟩
  change chartAt x y 0 (x^0 • z.val,y^0 • z.val,(0:L)) = _
  simp only [chartAt,LinearMap.coe_mk,AddHom.coe_mk,map_smul,Charts.clear,map_zero]

theorem chart_last (z : T) :
    ∃ t : K.under.ChartCycles x y, t.val = (base x z,base y z,0) ∧
      K.chartLast x y (Submodule.Quotient.mk z) = Submodule.Quotient.mk t := by
  refine ⟨K.chartZeroAt x y 0 (K.diag (x^0) (y^0) z),?_,K.zero_value x y 0 _⟩
  change chartAt x y 0 (x^0 • z,y^0 • z,(0:P)) = _
  simp only [chartAt,LinearMap.coe_mk,AddHom.coe_mk,map_smul,Charts.clear,map_zero]

end Support.Low
end
