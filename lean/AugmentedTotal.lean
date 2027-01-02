module

public import ModuleFractions
public import SupportedLimit

/-!
The augmented Čech total complex with actual localizations and the
usual sign convention. The finite representative carries a minus sign
in the overlap component when mapped into the total complex.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

/-- The augmented differential is the Čech differential plus the vertical
differential with sign (-1)^r in Čech degree r. -/
def TotalCycle (t : T) (u : Away x P) (v : Away y P) (w : Away (x*y) L) : Prop :=
  localMap x K.d u = base x t ∧ localMap y K.d v = base y t ∧
    -localMap (x*y) K.b w = Charts.restrict y x (mul_comm y x) v - Charts.restrict x y rfl u

def totalCycles : Submodule R (T × Away x P × Away y P × Away (x*y) L) where
  carrier := {z | K.TotalCycle x y z.1 z.2.1 z.2.2.1 z.2.2.2}
  zero_mem' := by simp [TotalCycle]
  add_mem' := by
    rintro a b ⟨au,av,aw⟩ ⟨bu,bv,bw⟩
    change K.TotalCycle _ _ _ _ _ _
    simp only [TotalCycle,Prod.fst_add,Prod.snd_add,map_add,au,av,bu,bv,neg_add,aw,bw]
    exact ⟨trivial,trivial,by abel⟩
  smul_mem' := by
    rintro r a ⟨au,av,aw⟩
    change K.TotalCycle _ _ _ _ _ _
    simp only [TotalCycle,Prod.smul_fst,Prod.smul_snd,map_smul,au,av,← smul_neg,aw,smul_sub]
    exact ⟨trivial,trivial,trivial⟩

def TotalBoundary (t : T) (u : Away x P) (v : Away y P) (w : Away (x*y) L) : Prop :=
  ∃ (r : P) (a : Away x L) (b : Away y L) (q : Away (x*y) Q),
    t = K.d r ∧ u = base x r - localMap x K.b a ∧ v = base y r - localMap y K.b b ∧
      w = Charts.restrict y x (mul_comm y x) b - Charts.restrict x y rfl a + localMap (x*y) K.c q

def totalBounds : Submodule R (K.totalCycles x y) where
  carrier := {z | K.TotalBoundary x y z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2}
  zero_mem' := ⟨0,0,0,0,by simp⟩
  add_mem' := by
    rintro z z' ⟨r,a,b,q,hr,ha,hb,hq⟩ ⟨s,c,d,w,hs,hc,hd,hw⟩
    refine ⟨r+s,a+c,b+d,q+w,?_⟩
    simp only [Submodule.coe_add,Prod.fst_add,Prod.snd_add,hr,hs,ha,hb,hq,hc,hd,hw,
      map_add]
    exact ⟨trivial,by abel,by abel,by abel⟩
  smul_mem' := by
    rintro s z ⟨r,a,b,q,hr,ha,hb,hq⟩
    refine ⟨s • r,s • a,s • b,s • q,?_⟩
    simp only [Submodule.coe_smul_of_tower,Prod.smul_fst,Prod.smul_snd,hr,ha,hb,hq,
      smul_add,smul_sub,map_smul]
    exact ⟨trivial,trivial,trivial,trivial⟩

abbrev Total := K.totalCycles x y ⧸ K.totalBounds x y

theorem fractions_cycle {n : ℕ} {t : T} {u v : P} {w : L}
    (h : K.Cycle (x^n) (y^n) t u v w) :
    K.TotalCycle x y t (frac x n u) (frac y n v) (-frac (x*y) n w) := by
  simp only [TotalCycle,local_frac,map_neg,neg_neg,restrict_frac,h.1,h.2.1,h.2.2,map_smul,
    Charts.clear,map_sub]
  exact ⟨trivial,trivial,trivial⟩

theorem fractions_boundary {n : ℕ} {t : T} {u v : P} {w : L}
    (h : K.Boundary (x^n) (y^n) t u v w) :
    K.TotalBoundary x y t (frac x n u) (frac y n v) (-frac (x*y) n w) := by
  obtain ⟨r,a,b,q,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨r,-frac x n a,-frac y n b,-frac (x*y) n q,rfl,?_⟩
  simp only [map_add,map_sub,map_neg,local_frac,restrict_frac,map_smul,Charts.clear,sub_neg_eq_add]
  exact ⟨trivial,trivial,by abel⟩

def numerator (n : ℕ) : K.cycles (x^n) (y^n) →ₗ[R] K.totalCycles x y where
  toFun z := ⟨(z.val.1,frac x n z.val.2.1,frac y n z.val.2.2.1,-frac (x*y) n z.val.2.2.2),
    K.fractions_cycle x y z.property⟩
  map_add' _ _ := by apply Subtype.ext; simp; abel
  map_smul' _ _ := by apply Subtype.ext; simp

def toTotal (n : ℕ) : K.Level x y n →ₗ[R] K.Total x y :=
  Submodule.mapQ _ _ (K.numerator x y n) fun _ hz => K.fractions_boundary x y hz

theorem compat (i j : ℕ) (h : i ≤ j) (z : K.cycles (x^i) (y^i)) :
    K.numerator x y j (K.transition (nextPair x y i j h) z) = K.numerator x y i z := by
  apply Subtype.ext
  simp only [numerator,transition,LinearMap.coe_mk,AddHom.coe_mk,nextPair_det]
  have hs {M : Type} [AddCommGroup M] [Module R M] (r : R) (v : M) :
      frac r j (r^(j-i) • v) = frac r i v := by
    simpa only [Nat.add_sub_of_le h] using Charts.shift r i (j-i) v
  simp [nextPair,hs]

end Support.Low
end
