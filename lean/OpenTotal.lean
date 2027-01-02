module

public import ModuleFractions
public import OpenOne

/-!
The unaugmented two-open differential on localized modules, with
a finite criterion for membership in its image.
-/

@[expose] public section
noncomputable section
namespace Support.Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (x y : R)

abbrev Pair (x y : R) (P L : Type) [AddCommGroup P] [AddCommGroup L]
    [Module R P] [Module R L] := Away x P × Away y P × Away (x*y) L

def chartAt (i : ℕ) : P × P × L →ₗ[R] Pair x y P L where
  toFun z := (frac x i z.1,frac y i z.2.1,frac (x*y) i z.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem later (i k : ℕ) (z : P × P × L) :
    chartAt x y (i+k) (Support.shift x y k z) = chartAt x y i z := by
  simp only [chartAt,Support.shift,LinearMap.coe_mk,AddHom.coe_mk,Charts.shift]

theorem later_of_le {i j : ℕ} (h : i ≤ j) (z : P × P × L) :
    chartAt x y j (Support.shift x y (j-i) z) = chartAt x y i z := by
  simpa only [Nat.add_sub_of_le h] using later x y i (j-i) z

theorem exhaust (z : Pair x y P L) (i : ℕ) :
    ∃ j ≥ i, ∃ t : P × P × L, z = chartAt x y j t := by
  obtain ⟨n,h,a,b,c,ha,hb,hc⟩ := common x y z.1 z.2.1 z.2.2 i
  exact ⟨n,h,(a,b,c),Prod.ext ha (Prod.ext hb hc)⟩

theorem clear_chart {i : ℕ} {z w : P × P × L}
    (h : chartAt x y i z = chartAt x y i w) :
    ∃ k, Support.shift x y k z = Support.shift x y k w := by
  simp only [chartAt,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq] at h
  obtain ⟨a,ha⟩ := equal _ _ h.1
  obtain ⟨b,hb⟩ := equal _ _ h.2.1
  obtain ⟨c,hc⟩ := equal _ _ h.2.2
  let k := a+b+c
  exact ⟨k,Prod.ext (ha k (by omega)) (Prod.ext (hb k (by omega)) (hc k (by omega)))⟩

end Support.Charts
end

noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

def openDifferential : Pair x y P L →ₗ[R] Pair x y T P where
  toFun z := (localMap x K.d z.1,localMap y K.d z.2.1,
    Charts.restrict y x (mul_comm y x) z.2.1 - Charts.restrict x y rfl z.1 -
      localMap (x*y) K.b z.2.2)
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_sub]

theorem open_at (i : ℕ) (z : P × P × L) :
    K.openDifferential x y (chartAt x y i z) = chartAt x y i (K.diff x y i z) := by
  simp only [openDifferential,chartAt,LinearMap.coe_mk,AddHom.coe_mk,local_frac,restrict_frac,
    diff_apply,map_sub]

theorem open_square (z : Pair x y L Q) :
    K.openDifferential x y (K.upper.openDifferential x y z) = 0 := by
  obtain ⟨i,_,v,rfl⟩ := exhaust x y z 0
  rw [open_at,open_at,higher,map_zero]

theorem open_image (i : ℕ) (z : T × T × P) :
    chartAt x y i z ∈ (K.openDifferential x y).range ↔
      ∃ j : ℕ, Support.shift x y j z ∈ (K.diff x y (i+j)).range := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨j,hj,v,rfl⟩ := exhaust x y t i
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [open_at,← later x y i l z] at ht
    obtain ⟨k,hk⟩ := clear_chart x y ht
    refine ⟨l+k,Support.shift x y k v,?_⟩
    rwa [← diff_shift,Support.shift_add,Nat.add_assoc] at hk
  rintro ⟨j,v,hv⟩
  exact ⟨chartAt x y (i+j) v,by rw [open_at,hv,later]⟩

end Support.Low
end
