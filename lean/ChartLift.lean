module

public import KoszulStage

/-!
Two-chart lifting with explicit numerators.
First extend a representative on the first chart. The discrepancy on
the second is then supported on the first coordinate axis. The two
transversality conditions used in this calculation are deliberately
different over the original ring and its residue ring.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
variable (K : Low R T P L Q) (x y p : R) (J : Submodule R L)

/-- A boundary modulo p. -/
def negligible : Submodule R P where
  carrier := {z | ∃ a t, z = K.b a + p • t}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,t,rfl⟩ ⟨b,u,rfl⟩
    exact ⟨a+b,t+u,by rw [map_add,smul_add]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a,t,rfl⟩
    exact ⟨r • a,r • t,by rw [map_smul,smul_add,smul_comm r p]⟩

theorem negligible_b (a : L) : K.b a ∈ K.negligible p :=
  ⟨a,0,by simp⟩

theorem negligible_p (u : P) : p • u ∈ K.negligible p :=
  ⟨0,u,by simp⟩

/-- The integral pairs with a specified constraint on their overlap. -/
def pairs (n : ℕ) : Submodule R (P × P) where
  carrier := {z | ∃ w ∈ J, K.Cycle (x^n) (y^n) 0 z.1 z.2 w}
  zero_mem' := ⟨0,J.zero_mem,by simp [Cycle]⟩
  add_mem' := by
    rintro ⟨a,b⟩ ⟨u,v⟩ ⟨w,hw,h⟩ ⟨w',hw',h'⟩
    exact ⟨w+w',J.add_mem hw hw',by
      simp only [Cycle,smul_zero,Prod.fst_add,Prod.snd_add] at *
      rw [map_add,map_add,map_add,h.1,h.2.1,h.2.2,h'.1,h'.2.1,h'.2.2,smul_add,smul_add]
      exact ⟨add_zero _,add_zero _,by abel⟩⟩
  smul_mem' := by
    rintro r ⟨u,v⟩ ⟨w,hw,h⟩
    refine ⟨r • w,J.smul_mem r hw,?_⟩
    simp only [Cycle,smul_zero,Prod.smul_fst,Prod.smul_snd] at *
    rw [map_smul,map_smul,map_smul,h.1,h.2.1,h.2.2,smul_sub,
      smul_comm r (x^n),smul_comm r (y^n)]
    exact ⟨smul_zero _ ,smul_zero _,rfl⟩

theorem pair_shift {n : ℕ} {u v : P} (h : (u,v) ∈ K.pairs x y J n) (k : ℕ) :
    (x^k • u,y^k • v) ∈ K.pairs x y J (n+k) := by
  obtain ⟨w,hw,hz⟩ := h
  have hc := K.change (Change.powers x y n k) hz
  exact ⟨_,J.smul_mem ((x*y)^k) hw,by simpa [Change.powers,Change.det,mul_pow] using hc⟩

theorem pair_rel {n : ℕ} {u v : P} (h : (u,v) ∈ K.pairs x y J n) :
    x^n • v - y^n • u ∈ K.negligible p := by
  obtain ⟨w,_,hz⟩ := h
  exact hz.2.2 ▸ K.negligible_b p w

/-- First-open components which extend, after increasing the level. -/
def firstLift (n : ℕ) : Submodule R P where
  carrier := {z | ∃ (k : ℕ) (u v : P), (u,v) ∈ K.pairs x y J (n+k) ∧
    x^k • z - u ∈ K.negligible p}
  zero_mem' := ⟨0,0,0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro a b ⟨i,u,v,hu,ha⟩ ⟨j,w,t,hw,hb⟩
    refine ⟨i+j,x^j • u + x^i • w,y^j • v + y^i • t,?_,?_⟩
    · have hi := K.pair_shift x y J hu j
      have hj := K.pair_shift x y J hw i
      rw [Nat.add_assoc] at hi
      rw [Nat.add_assoc,Nat.add_comm j i] at hj
      exact Submodule.add_mem _ hi hj
    · have hh := Submodule.add_mem _ (Submodule.smul_mem _ (x^j) ha)
        (Submodule.smul_mem _ (x^i) hb)
      rw [smul_sub,smul_sub,← mul_smul,← mul_smul,mul_comm (x^j),← pow_add,sub_add_sub_comm] at hh
      rwa [smul_add]
  smul_mem' := by
    rintro r a ⟨i,u,v,hu,ha⟩
    exact ⟨i,r • u,r • v,Submodule.smul_mem _ r hu,by
      rw [smul_comm (x^i),← smul_sub]; exact Submodule.smul_mem _ r ha⟩

theorem negligible_firstLift (n : ℕ) : K.negligible p ≤ K.firstLift x y p J n :=
  fun z hz => ⟨0,0,0,Submodule.zero_mem _,by simpa using hz⟩

theorem pull_first {z : P} (n k : ℕ) (h : x^k • z ∈ K.firstLift x y p J (n+k)) :
    z ∈ K.firstLift x y p J n := by
  obtain ⟨i,u,v,hu,he⟩ := h
  rw [Nat.add_assoc] at hu
  rw [← mul_smul,mul_comm,← pow_add] at he
  exact ⟨k+i,u,v,hu,he⟩

/-- Classes represented only on the second open, with overlap in J. -/
def axis : Submodule R P where
  carrier := {z | K.d z = 0 ∧ ∃ (k : ℕ) (w : L), w ∈ J ∧ K.b w = x^k • z}
  zero_mem' := ⟨map_zero _,0,0,J.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,i,w,hw,hwa⟩ ⟨hb,j,v,hv,hvb⟩
    refine ⟨by rw [map_add,ha,hb,add_zero],i+j,_,J.add_mem (J.smul_mem (x^j) hw)
      (J.smul_mem (x^i) hv),?_⟩
    rw [map_add,map_smul,map_smul,hwa,hvb,← mul_smul,← mul_smul,
      mul_comm (x^j),pow_add,smul_add]
  smul_mem' := by
    rintro r a ⟨ha,i,w,hw,hwa⟩
    exact ⟨by rw [map_smul,ha,smul_zero],i,_,J.smul_mem r hw,by rw [map_smul,hwa,smul_comm]⟩

theorem axis_killed {z : P} (h : z ∈ K.axis x J) : ∃ k : ℕ, x^k • z ∈ K.negligible p := by
  obtain ⟨_,k,w,_,he⟩ := h
  exact ⟨k,he ▸ K.negligible_b p w⟩

/-- On this submodule x becomes invertible on the second open modulo boundaries. -/
def transverse : Submodule R P where
  carrier := {z | ∀ n : ℕ, ∃ (m : ℕ) (r : R), (y^m - r*x^n) • z ∈ K.negligible p}
  zero_mem' := fun _ => ⟨0,0,by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨i,r,hr⟩ := ha n
    obtain ⟨j,s,hs⟩ := hb n
    -- Use the product of the two annihilators.
    refine ⟨i+j,y^i*s + r*y^j - r*s*x^n,?_⟩
    rw [pow_add,show y^i*y^j - (y^i*s + r*y^j - r*s*x^n)*x^n =
      (y^i-r*x^n)*(y^j-s*x^n) by ring,smul_add]
    exact Submodule.add_mem _ (by rw [mul_comm,mul_smul]; exact Submodule.smul_mem _ _ hr)
      (by rw [mul_smul]; exact Submodule.smul_mem _ _ hs)
  smul_mem' := by
    intro r a ha n
    obtain ⟨i,s,hs⟩ := ha n
    exact ⟨i,s,by rw [smul_comm]; exact Submodule.smul_mem _ _ hs⟩

theorem negligible_transverse : K.negligible p ≤ K.transverse x y p :=
  fun _ hz _ => ⟨0,0,Submodule.smul_mem _ _ hz⟩

theorem transverse_eliminate {z : P} (n : ℕ)
    (hz : z ∈ K.axis x J ⊔ K.transverse x y p)
    (he : x^n • z ∈ K.negligible p) :
    ∃ (k : ℕ) (u : P), (0,u) ∈ K.pairs x y J (n+k) ∧ y^k • z - u ∈ K.negligible p := by
  rcases Submodule.mem_sup.mp hz with ⟨a,ha,b,hb,rfl⟩
  obtain ⟨hd,i,w,hw,hw'⟩ := ha
  have h₁ : x^(n+i) • b ∈ K.negligible p := by
    have h := Submodule.smul_mem _ (x^i) he
    rw [← mul_smul,mul_comm,smul_add] at h
    rw [pow_add]
    have h' := Submodule.smul_mem _ (x^n) (K.negligible_b p w)
    rw [hw',← mul_smul] at h'
    simpa using Submodule.sub_mem _ h h'
  obtain ⟨j,r,hr⟩ := hb (n+i)
  rw [sub_smul,mul_smul] at hr
  have h₂ : y^j • b ∈ K.negligible p := by
    simpa using Submodule.add_mem _ hr (Submodule.smul_mem _ r h₁)
  refine ⟨i+j,y^(i+j) • a,⟨_,J.smul_mem (y^(i+j)*x^(n+j)) hw,?_⟩,?_⟩
  · simp only [Cycle,map_zero,smul_zero,map_smul,hd,hw',sub_zero]
    simp only [true_and,← mul_smul]
    congr 1
    ring
  rw [smul_add,add_sub_cancel_left,pow_add,mul_smul]
  exact Submodule.smul_mem _ _ h₂

theorem patch_pair (n : ℕ) {u v : P}
    (hu : u ∈ K.firstLift x y p J n)
    (hv : ∀ z : P, (∃ a, K.d z = p • a) →
      ∃ i : ℕ, y^i • z ∈ K.axis x J ⊔ K.transverse x y p)
    (hd : ∃ a, K.d v = p • a)
    (he : x^n • v - y^n • u ∈ K.negligible p) :
    ∃ (k : ℕ) (a b : P), (a,b) ∈ K.pairs x y J (n+k) ∧
      x^k • u - a ∈ K.negligible p ∧ y^k • v - b ∈ K.negligible p := by
  obtain ⟨i,a,b,hab,ha⟩ := hu
  have hh : x^(n+i) • (y^i • v - b) ∈ K.negligible p := by
    have h := Submodule.sub_mem _ (Submodule.smul_mem _ ((x*y)^i) he)
      (K.pair_rel x y p J hab)
    have h' := Submodule.add_mem _ h (Submodule.smul_mem _ (y^(n+i)) ha)
    convert h' using 1
    simp only [smul_sub,← mul_smul]
    module
  obtain ⟨j,hj⟩ := hv (y^i • v - b) (by
    obtain ⟨t,ht⟩ := hd
    obtain ⟨w,_,hw⟩ := hab
    refine ⟨y^i • t,?_⟩
    have hb : K.d b = 0 := hw.2.1.trans (smul_zero _)
    rw [map_sub,map_smul,hb,sub_zero,ht,smul_comm])
  obtain ⟨l,c,hc,hl⟩ := K.transverse_eliminate x y p J (n+i+j) hj (by
    rw [pow_add,mul_comm,mul_smul,smul_comm (x^(n+i)) (y^j)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hh))
  have hl' := K.pair_shift x y J hab (j+l)
  rw [Nat.add_assoc (n+i)] at hc
  have hg := Submodule.add_mem _ hl' hc
  simp only [Prod.mk_add_mk,add_zero] at hg
  rw [Nat.add_assoc] at hg
  refine ⟨i+(j+l),_,_,hg,?_,?_⟩
  · rw [pow_add,mul_comm,mul_smul,← smul_sub]
    exact Submodule.smul_mem _ _ ha
  rw [← mul_smul,mul_comm,← pow_add,smul_sub,← mul_smul,mul_comm,← pow_add,sub_sub] at hl
  exact hl

/-- A line generator which extends through either one of the two charts.
The weaker relation in residue characteristic is used on the other chart. -/
def Line (z : P) : Prop := K.d z = 0 ∧ ∃ (f : R) (w : L), w ∈ J ∧ K.b w = f • z ∧
  (∀ n : ℕ, ∃ (m : ℕ) (a b c : R), y^m = a*x^n + b*f + p*c) ∧
  ((∀ n : ℕ, ∃ (m : ℕ) (a b : R), y^m = a*x^n + b*f) ∨
    (∀ m : ℕ, ∃ (l : ℕ) (d e : R), x^l = d*y^m + e*f))

theorem line_transverse {z : P} (h : K.Line x y p J z) :
    z ∈ K.transverse x y p := by
  obtain ⟨_,f,w,_,he,hr,_⟩ := h
  intro n
  obtain ⟨m,a,b,c,hc⟩ := hr n
  refine ⟨m,a,b • w,c • z,?_⟩
  rw [hc,map_smul,he]
  module

theorem axis_first {z : P} (h : z ∈ K.axis x J) (n : ℕ) :
    z ∈ K.firstLift x y p J n := by
  obtain ⟨k,hk⟩ := K.axis_killed x p J h
  exact K.pull_first x y p J n k (K.negligible_firstLift x y p J _ hk)

theorem line_first {z : P} (h : K.Line x y p J z) (n : ℕ) :
    z ∈ K.firstLift x y p J n := by
  obtain ⟨hd,f,w,hw,he,hr,hf⟩ := h
  rcases hf with h | h
  · obtain ⟨m,a,b,hb⟩ := h n
    refine ⟨m,x^m • z,(y^n*a) • z,⟨_,J.smul_mem (-(x^m*y^n*b)) hw,?_⟩,by simp⟩
    simp only [Cycle,map_smul,hd,he,smul_zero,true_and,pow_add,hb]
    module
  obtain ⟨m,a,b,c,hc⟩ := hr n
  obtain ⟨l,d,e,he'⟩ := h m
  refine ⟨l+m,(x^(n+m)*d*a) • z,(y^(n+l)*a) • z,
    ⟨_,J.smul_mem (x^(n+m)*y^(n+l)*a*e) hw,?_⟩,?_⟩
  · simp only [Cycle,map_smul,hd,he,smul_zero,true_and,pow_add,he']
    module
  refine ⟨(x^m*(e+d*b)) • w,(x^m*d*c) • z,?_⟩
  rw [map_smul,he,pow_add,pow_add,he',hc]
  module

def generators : Submodule R P := K.negligible p ⊔ K.axis x J ⊔
    Submodule.span R {z | K.Line x y p J z}

/-- Only first homology is used for the two charts. -/
def Charts : Prop := ∀ z, (∃ a, K.d z = p • a) →
  (∃ i : ℕ, x^i • z ∈ K.generators x y p J) ∧
  (∃ i : ℕ, y^i • z ∈ K.generators x y p J)

theorem open_lift (hc : K.Charts x y p J) (n : ℕ) {u v : P}
    (hu : ∃ a, K.d u = p • a) (hv : ∃ a, K.d v = p • a)
    (he : x^n • v - y^n • u ∈ K.negligible p) :
    ∃ (k : ℕ) (a b : P), (a,b) ∈ K.pairs x y J (n+k) ∧
      x^k • u - a ∈ K.negligible p ∧ y^k • v - b ∈ K.negligible p := by
  apply K.patch_pair x y p J n _ _ hv he
  · obtain ⟨i,hi⟩ := (hc u hu).1
    apply K.pull_first x y p J n i
    refine (show K.generators x y p J ≤ K.firstLift x y p J (n+i) from ?_) hi
    exact sup_le (sup_le (K.negligible_firstLift _ _ _ _ _)
      (fun _ h => K.axis_first x y p J h _))
      (Submodule.span_le.mpr (fun _ h => K.line_first x y p J h _))
  intro z hz
  obtain ⟨i,hi⟩ := (hc z hz).2
  refine ⟨i,(show K.generators x y p J ≤ K.axis x J ⊔ K.transverse x y p from ?_) hi⟩
  exact sup_le (sup_le (le_sup_of_le_right (K.negligible_transverse _ _ _)) le_sup_left)
    (le_sup_of_le_right (Submodule.span_le.mpr (fun _ h => K.line_transverse x y p J h)))

end Support.Low
end
