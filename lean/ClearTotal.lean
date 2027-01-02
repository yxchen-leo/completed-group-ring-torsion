module

public import AugmentedTotal

/-!
Every localized cycle has a common-denominator representative.
A representative that is a boundary becomes one at a finite later stage.
Neither statement requires regularity on the chain modules.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Charts
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

theorem clear_cycle {n : ℕ} {t : T} {u v : P} {w : L}
    (h : K.TotalCycle x y t (frac x n u) (frac y n v) (-frac (x*y) n w)) :
    ∃ k : ℕ, K.Cycle (x^(n+k)) (y^(n+k)) t (x^k • u) (y^k • v) ((x*y)^k • w) := by
  have hx : frac x n (K.d u) = frac x n (x^n • t) := by
    rw [← local_frac,h.1,map_smul,Charts.clear]
  have hy : frac y n (K.d v) = frac y n (y^n • t) := by
    rw [← local_frac,h.2.1,map_smul,Charts.clear]
  have hz : frac (x*y) n (K.b w) = frac (x*y) n (x^n • v - y^n • u) := by
    simpa only [map_neg,neg_neg,local_frac,restrict_frac,map_sub] using h.2.2
  obtain ⟨i,hi⟩ := Charts.equal _ _ hx
  obtain ⟨j,hj⟩ := Charts.equal _ _ hy
  obtain ⟨l,hl⟩ := Charts.equal _ _ hz
  let k := i+j+l
  refine ⟨k,?_,?_,?_⟩
  · rw [map_smul,hi k (by omega),← mul_smul,← pow_add,add_comm]
  · rw [map_smul,hj k (by omega),← mul_smul,← pow_add,add_comm]
  rw [map_smul,hl k (by omega),smul_sub,mul_pow,← mul_smul,← mul_smul,← mul_smul,
    ← mul_smul,pow_add,pow_add]
  congr 2 <;> ring

theorem total_rep (z : K.totalCycles x y) :
    ∃ n, ∃ v : K.cycles (x^n) (y^n), z = K.numerator x y n v := by
  rcases z with ⟨⟨t,u,v,w⟩,h⟩
  obtain ⟨n,_,a,b,c,rfl,rfl,hc⟩ := Charts.common x y u v (-w) 0
  replace hc := neg_eq_iff_eq_neg.mp hc
  subst w
  obtain ⟨k,hk⟩ := K.clear_cycle x y h
  refine ⟨n+k,⟨⟨_,_,_,_⟩,hk⟩,?_⟩
  apply Subtype.ext
  simp only [numerator,LinearMap.coe_mk,AddHom.coe_mk,Charts.shift]

theorem clear_at {n : ℕ} {t : T} {u v : P} {w : L} (r : P) (a b : L) (q : Q)
    (ht : t = K.d r)
    (hu : frac x n u = base x r - localMap x K.b (-frac x n a))
    (hv : frac y n v = base y r - localMap y K.b (-frac y n b))
    (hw : -frac (x*y) n w = Charts.restrict y x (mul_comm y x) (-frac y n b) -
      Charts.restrict x y rfl (-frac x n a) + localMap (x*y) K.c (-frac (x*y) n q)) :
    ∃ k : ℕ, K.Boundary (x^(n+k)) (y^(n+k)) t (x^k • u) (y^k • v) ((x*y)^k • w) := by
  have hx : frac x n u = frac x n (x^n • r + K.b a) := by
    rw [hu,map_neg,sub_neg_eq_add,local_frac,map_add,map_smul,Charts.clear]
  have hy : frac y n v = frac y n (y^n • r + K.b b) := by
    rw [hv,map_neg,sub_neg_eq_add,local_frac,map_add,map_smul,Charts.clear]
  have hz : frac (x*y) n w = frac (x*y) n (x^n • b - y^n • a + K.c q) := by
    rw [← neg_inj,hw,map_neg,map_neg,map_neg,restrict_frac,restrict_frac,local_frac,map_add,map_sub]
    abel
  obtain ⟨i,hi⟩ := Charts.equal _ _ hx
  obtain ⟨j,hj⟩ := Charts.equal _ _ hy
  obtain ⟨l,hl⟩ := Charts.equal _ _ hz
  let k := i+j+l
  refine ⟨k,r,x^k • a,y^k • b,(x*y)^k • q,ht,?_,?_,?_⟩
  · rw [hi k (by omega),smul_add,map_smul,← mul_smul,← pow_add,add_comm k]
  · rw [hj k (by omega),smul_add,map_smul,← mul_smul,← pow_add,add_comm k]
  rw [hl k (by omega),smul_add,smul_sub,map_smul]
  congr 1
  rw [mul_pow,← mul_smul,← mul_smul,← mul_smul,← mul_smul,pow_add,pow_add]
  congr 2 <;> ring

theorem clear_boundary {n : ℕ} {t : T} {u v : P} {w : L}
    (h : K.TotalBoundary x y t (frac x n u) (frac y n v) (-frac (x*y) n w)) :
    ∃ k : ℕ, K.Boundary (x^(n+k)) (y^(n+k)) t (x^k • u) (y^k • v) ((x*y)^k • w) := by
  obtain ⟨r,a,b,q,ht,hu,hv,hw⟩ := h
  obtain ⟨j,hj,a',b',q',ha,hb,hq⟩ := Charts.common x y (-a) (-b) (-q) n
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [neg_eq_iff_eq_neg.mp ha,← Charts.shift x n i u] at hu
  rw [neg_eq_iff_eq_neg.mp hb,← Charts.shift y n i v] at hv
  rw [neg_eq_iff_eq_neg.mp ha,neg_eq_iff_eq_neg.mp hb,neg_eq_iff_eq_neg.mp hq,
    ← Charts.shift (x*y) n i w] at hw
  obtain ⟨k,hk⟩ := K.clear_at x y r a' b' q' ht hu hv hw
  refine ⟨i+k,?_⟩
  simpa only [← mul_smul,← pow_add,add_comm k i,Nat.add_assoc] using hk

end Support.Low
end
