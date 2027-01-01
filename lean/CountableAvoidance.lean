module

public import IntegralGrid
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Countable avoidance for the algebraic tensor product

We keep track of finitely many linear identities satisfied by the right
factors of a tensor relation. A germ packages the passage from all finite
systems of identities to a linear map. This works over a countable ring,
including the rings of prime-power order.
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct Filter
noncomputable section
variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]

abbrev Pos (I : Type) (n : ℕ) := I ⊕ Fin n ⊕ Fin n ⊕ Fin n
abbrev Code (R I : Type) := Σ n : ℕ, (Fin n → R) × Set (Pos I n × Pos I n)
def entries {n : ℕ} (u : I → A) (c : Fin n → R) (x y : Fin n → A) : Pos I n → A :=
  Sum.elim u (Sum.elim x (Sum.elim y fun j => x j + c j • y j))

def matchesCode (u : I → A) (s : Code R I) : Prop :=
  ∃ x y : Fin s.1 → A, ∀ i j, (i,j) ∈ s.2.2 →
    entries u s.2.1 x y i = entries u s.2.1 x y j

theorem local_code (u : I → A) (s : Finset (A × R × A)) :
    ∃ k : Code R I, matchesCode u k ∧ ∀ v : I → A, matchesCode v k →
      ∃ w : A → A, v = w ∘ u ∧ ∀ t ∈ s, w (t.1 + t.2.1 • t.2.2) = w t.1 + t.2.1 • w t.2.2 := by
  let a (j : Fin s.card) := (s.equivFin.symm j).val
  let b := entries u (fun j => (a j).2.1) (fun j => (a j).1) (fun j => (a j).2.2)
  refine ⟨⟨s.card, (fun j => (a j).2.1), {ij | b ij.1 = b ij.2}⟩,
    ⟨(fun j => (a j).1), (fun j => (a j).2.2), fun _ _ h => h⟩, ?_⟩
  rintro v ⟨x,y,h⟩
  obtain ⟨w, hw⟩ := (Function.factorsThrough_iff (f := b)
    (entries v (fun j => (a j).2.1) x y)).mp (fun {i j} e => h i j e)
  refine ⟨w,funext fun i => congrFun hw (.inl i),fun t ht => ?_⟩
  have h' (j : Fin s.card) : w ((a j).1 + (a j).2.1 • (a j).2.2) =
      w (a j).1 + (a j).2.1 • w (a j).2.2 :=
    (congrFun hw (.inr (.inr (.inr j)))).symm.trans
      (congrArg₂ (· + ·) (congrFun hw (.inr (.inl j)))
        (congrArg ((a j).2.1 • ·) (congrFun hw (.inr (.inr (.inl j))))))
  simpa only [a, Equiv.symm_apply_apply] using h' (s.equivFin ⟨t,ht⟩)

abbrev Tests (R A : Type) := Finset (A × R × A)

theorem lift_tests (w : Tests R A → A → A)
    (h : ∀ s, ∀ t ∈ s, w s (t.1 + t.2.1 • t.2.2) = w s t.1 + t.2.1 • w s t.2.2) :
    ∃ L : (A ⊗[R] A) →ₗ[R] Germ (atTop : Filter (Tests R A)) (A ⊗[R] A),
      ∀ a b : A, L (a ⊗ₜ[R] b) = Germ.coeRingHom atTop (fun s => a ⊗ₜ[R] w s b) := by
  refine ⟨TensorProduct.lift (LinearMap.mk₂ R
    (fun a b : A => Germ.coeRingHom atTop (fun s => a ⊗ₜ[R] w s b)) ?_ ?_ ?_ ?_),fun _ _ => rfl⟩
  all_goals simp only [Germ.coe_coeRingHom, ← Germ.coe_add, ← Germ.coe_smul, Germ.coe_eq]
  · exact fun a b n => Eventually.of_forall fun s => add_tmul a b (w s n)
  · exact fun c a n => Eventually.of_forall fun s => smul_tmul' c a (w s n)
  · refine fun a b c => (eventually_finset_mem_atTop (b, (1 : R), c)).mono fun s hs => ?_
    simpa only [one_smul, tmul_add, Pi.add_apply] using
      congrArg (fun z => a ⊗ₜ[R] z) (h s _ hs)
  refine fun c a b => ((eventually_finset_mem_atTop ((0 : A), c, b)).and
    (eventually_finset_mem_atTop ((0 : A), (1 : R), (0 : A)))).mono fun s hs => ?_
  have hz : w s 0 = 0 := by simpa using (h s _ hs.2).symm
  simpa only [zero_add, hz, tmul_smul, Pi.smul_apply] using
    congrArg (fun z => a ⊗ₜ[R] z) (h s _ hs.1)

abbrev TT (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] := TensorProduct R A A

noncomputable def leftT (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] : A →+* TT R A :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toRingHom

noncomputable def rightT (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] : A →+* TT R A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom

noncomputable def deltaT (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A] (a b : A) : TT R A := leftT R A a - rightT R A b

theorem delta_mul (a b c d : A) :
    deltaT R a b * (c ⊗ₜ[R] d) = (a*c) ⊗ₜ[R] d - c ⊗ₜ[R] (b*d) := by
  change (a ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] b) * _ = _
  rw [sub_mul,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul]

def SmallRel (J : Ideal (TT R A)) : Prop :=
  ∃ s : Set (A × A), s.Countable ∧
    (∀ p ∈ s, deltaT R p.1 p.2 ∈ J) ∧
    ∀ z ∈ J, ∃ (n : ℕ) (p : Fin n → s) (a b : Fin n → A),
      z = ∑ i, deltaT R (p i).val.1 (p i).val.2 * (a i ⊗ₜ[R] b i)

theorem small_bot : SmallRel (⊥ : Ideal (TT R A)) := by
  refine ⟨∅,Set.countable_empty,by simp,fun z hz => ?_⟩
  exact ⟨0,Fin.elim0,0,0,by simpa using hz⟩

theorem small_aug {J : Ideal (TT R A)} (hs : SmallRel J) (u v : A) :
    SmallRel (aug J (deltaT R u v)) := by
  obtain ⟨s,hc,hs,hz⟩ := hs
  let t := insert (u,v) s
  refine ⟨t,hc.insert _,?_,?_⟩
  · rintro p (hp|hp)
    · rw [hp]
      exact aug_mem _ _
    · exact le_aug _ _ (hs p hp)
  intro z h
  obtain ⟨w,hw⟩ := aug_split h
  obtain ⟨n,p,a,b,hp⟩ := hz _ hw
  obtain ⟨m,c,d,he⟩ := TensorProduct.exists_sum_tmul_eq w
  let f : Fin n → t := fun i => ⟨(p i).val,Set.mem_insert_of_mem _ (p i).property⟩
  let g : Fin m → t := fun _ => ⟨(u,v),Set.mem_insert _ _⟩
  refine ⟨n+m,Fin.addCases f g,Fin.addCases a c,Fin.addCases b d,?_⟩
  simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,f,g]
  rw [← hp,← Finset.mul_sum,← he,mul_comm (deltaT R u v),sub_add_cancel]

def rightData {n m : ℕ} {s : Set (A × A)} (p : Fin m → s) (f : A)
    (b : Fin n → A) (d : Fin m → A) : (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m) → A :=
  Sum.elim (Sum.elim b (fun i => f * b i)) (Sum.elim d (fun i => (p i).val.2 * d i))

abbrev Kind (R : Type) (n m : ℕ) := Code R ((Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m))

def forces {n m : ℕ} {s : Set (A × A)} (p : Fin m → s) (f : A)
    (a : Fin n → A) (c : Fin m → A) (σ : Kind R n m) : Prop :=
  ∀ (g : A) (b' : Fin n → A) (d' : Fin m → A),
    matchesCode (rightData p g b' d') σ →
    deltaT R f g * (∑ i, a i ⊗ₜ[R] b' i) =
      ∑ j, deltaT R (p j).val.1 (p j).val.2 * (c j ⊗ₜ[R] d' j)

theorem relay_delta {n m : ℕ} {s : Set (A × A)} (p : Fin m → s)
    (f : A) (a b : Fin n → A) (c d : Fin m → A)
    (h : deltaT R f f * (∑ i, a i ⊗ₜ[R] b i) =
      ∑ j, deltaT R (p j).val.1 (p j).val.2 * (c j ⊗ₜ[R] d j)) :
    ∃ σ : Kind R n m, matchesCode (rightData p f b d) σ ∧ forces p f a c σ := by
  by_contra! hn
  simp only [forces, not_forall] at hn
  choose σ hm hσ using local_code (rightData p f b d) (R := R)
  choose g b' d' hv hn' using fun t => hn _ (hm t)
  choose w hw hw' using fun t => hσ t _ (hv t)
  obtain ⟨L, hL⟩ := lift_tests w hw'
  have e₁ : ∀ t i, w t (b i) = b' t i := fun t i => (congrFun (hw t) (.inl (.inl i))).symm
  have e₂ : ∀ t i, w t (f * b i) = g t * b' t i := fun t i => (congrFun (hw t) (.inl (.inr i))).symm
  have e₃ : ∀ t j, w t (d j) = d' t j := fun t j => (congrFun (hw t) (.inr (.inl j))).symm
  have e₄ : ∀ t j, w t ((p j).val.2 * d j) = (p j).val.2 * d' t j :=
    fun t j => (congrFun (hw t) (.inr (.inr j))).symm
  have h' := congrArg L h
  simp only [Finset.mul_sum, delta_mul, map_sum, map_sub, hL, e₁, e₂, e₃, e₄] at h'
  simp only [← map_sub, ← map_sum] at h'
  obtain ⟨t,ht⟩ := (Germ.coe_eq.mp h').exists
  exact hn' t (by simpa only [Finset.sum_apply, Pi.sub_apply, Finset.mul_sum, delta_mul] using ht)

variable {ι : Type}

def Block (t : TT R A) (J : Ideal (TT R A)) (f : ι → A)
    {s : Set (A × A)} {n m : ℕ} (p : Fin m → s) (σ : Kind R n m) : Set ι :=
  {i | ∃ (a b : Fin n → A) (c d : Fin m → A),
     matchesCode (rightData p (f i) b d) σ ∧ forces p (f i) a c σ ∧
     ∀ r : ℕ, t^r * (∑ j, a j ⊗ₜ[R] b j) ∉ J}

def Apart (t : TT R A) (f : ι → A) : Prop :=
  ∀ i j, i ≠ j → ∃ n : ℕ, leftT R A (f i) - leftT R A (f j) ∣ t^n

theorem block_finite [IsNoetherianRing A] {t : TT R A} {J : Ideal (TT R A)}
    {s : Set (A × A)} (hs : ∀ p ∈ s, deltaT R p.1 p.2 ∈ J)
    {f : ι → A} (hf : Apart t f) {n m : ℕ}
    (p : Fin m → s) (σ : Kind R n m) : (Block t J f p σ).Finite := by
  classical
  let I := Block t J f p σ
  have h : ∀ i : I, ∃ (a b : Fin n → A) (c d : Fin m → A),
      matchesCode (rightData p (f i.val) b d) σ ∧ forces p (f i.val) a c σ ∧
      ∀ r : ℕ, t^r * (∑ j, a j ⊗ₜ[R] b j) ∉ J := fun i => i.property
  choose a b c d H using h
  let q := Ideal.Quotient.mk J
  let φ : I → (Fin n → A) → TT R A ⧸ J :=
    fun i z => q (∑ j, z j ⊗ₜ[R] b i j)
  refine Set.finite_coe_iff.mp (finite_eigen (q.comp (leftT R A)) (q t) a
    (fun i => q (leftT R A (f i.val))) (fun i => q (rightT R A (f i.val))) φ ?_ ?_ ?_ ?_ ?_)
  · intro i z w
    simp only [φ,Pi.add_apply,add_tmul,Finset.sum_add_distrib,map_add]
  · intro i r z
    change q _ = q (r ⊗ₜ[R] (1 : A)) * q _
    rw [← map_mul,Finset.mul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  · intro i j hij
    obtain ⟨r,h⟩ := hf i.val j.val (fun e => hij (Subtype.ext e))
    refine ⟨r,?_⟩
    rw [← map_sub,← map_pow]
    exact map_dvd q h
  · intro i j
    have e := (H j).2.1 (f i.val) (b i) (d i) (H i).1
    have hm : deltaT R (f j.val) (f i.val) * (∑ u, a j u ⊗ₜ[R] b i u) ∈ J := by
      rw [e]
      exact J.sum_mem (fun u _ => J.mul_mem_right _ (hs _ (p u).property))
    rw [← map_sub, show rightT R A (f i.val) - leftT R A (f j.val) =
      -deltaT R (f j.val) (f i.val) by rw [deltaT,neg_sub]]
    dsimp only [φ]
    rw [← map_mul,neg_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.neg_mem hm)
  · intro i r
    dsimp only [φ]
    rw [← map_pow,← map_mul]
    exact fun e => (H i).2.2 r (Ideal.Quotient.eq_zero_iff_mem.mp e)

theorem exceptional_countable [Countable R] [IsNoetherianRing A] {t : TT R A} {J : Ideal (TT R A)}
    (hj : SmallRel J) {f : ι → A} (hf : Apart t f) :
    {i | ¬ Canc t J (deltaT R (f i) (f i))}.Countable := by
  classical
  obtain ⟨s,hc,hs,hz⟩ := hj
  have := hc.to_subtype
  have count : (⋃ (n : ℕ) (m : ℕ) (p : Fin m → s) (σ : Kind R n m),
      Block t J f p σ).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun p => Set.countable_iUnion fun σ =>
        (block_finite hs hf p σ).countable
  refine count.mono ?_
  intro i hi
  change ¬ Canc t J (deltaT R (f i) (f i)) at hi
  unfold Canc at hi
  push Not at hi
  obtain ⟨z,h,r⟩ := hi
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  obtain ⟨m,p,c,d,e⟩ := hz _ h
  obtain ⟨σ,hm,hσ⟩ := relay_delta p (f i) a b c d e
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨p,
    Set.mem_iUnion.mpr ⟨σ,a,b,c,d,hm,hσ,r⟩⟩⟩⟩

/-- Countable avoidance (Section 2.4). The base map need not be injective. -/
theorem countable_avoidance (R : Type) [CommRing R] [Countable R] [Algebra R A]
    [IsNoetherianRing A] (f : ι → A) (hf : ∀ i j, i ≠ j → IsUnit (f i - f j)) :
    {i | ¬ IsRegular (deltaT R (f i) (f i))}.Countable := by
  have h : Apart (1 : TT R A) f := fun i j hij =>
    ⟨0, (map_sub (leftT R A) (f i) (f j)) ▸ (hf i j hij).map (leftT R A) |>.dvd⟩
  refine (exceptional_countable small_bot h).mono ?_
  intro i hi hc
  have hl : ∀ x, deltaT R (f i) (f i) * x = 0 → x = 0 := by simpa [Canc] using hc
  exact hi (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff.mpr
    ⟨hl, fun x hx => hl x ((mul_comm _ x).trans hx)⟩))

variable {E : Type} [CommRing E]

def Ready (q : TT R A →+* E) (I : Ideal E) : Prop := SmallRel (I.comap q)

def Entry (q : TT R A →+* E) (d : E) : Prop :=
  ∃ (a b : A) (u : E), IsUnit u ∧ d = q (deltaT R a b) * u

def Vary (q : TT R A →+* E) (t : TT R A) (d : ι → E) : Prop :=
  ∃ f : ι → A, Apart t f ∧ ∀ i, ∃ u : E, IsUnit u ∧ d i = q (deltaT R (f i) (f i)) * u

theorem vary_entry {q : TT R A →+* E} {t : TT R A} {d : ι → E} (h : Vary q t d) (i : ι) :
    Entry q (d i) := by
  obtain ⟨f,_,h⟩ := h
  exact ⟨f i,f i,h i⟩

theorem entry_left (q : TT R A →+* E) (x : A) : Entry q (q (leftT R A x)) :=
  ⟨x,0,1,isUnit_one,by simp [deltaT]⟩

theorem ready_aug {q : TT R A →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {d : E} (hi : Ready q I) (he : Entry q d) : Ready q (aug I d) := by
  obtain ⟨a,b,u,hu,rfl⟩ := he
  unfold Ready
  rw [aug_mul_unit _ _ hu,comap_aug hq]
  exact small_aug hi _ _

theorem vary_canc [Countable R] [IsNoetherianRing A] {q : TT R A →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {t : TT R A} {d : ι → E} (hi : Ready q I) (hd : Vary q t d) :
    Usual (fun i => Canc (q t) I (d i)) := by
  obtain ⟨f,hf,he⟩ := hd
  refine (exceptional_countable hi hf).mono ?_
  intro i hni h
  obtain ⟨u,hu,e⟩ := he i
  apply hni
  rw [e]
  exact canc_mul_unit hu (canc_image hq h)

theorem axis_canc [Countable R] [IsNoetherianRing A] {q : TT R A →+* E} (hq : Function.Surjective q)
    (h0 : Ready q ⊥) (w : A) {t : TT R A} {d : ι → E} (hd : Vary q t d) :
    Usual (fun i => ∀ n : ℕ, Canc (q t) (aug ⊥ ((q (leftT R A w))^n)) (d i)) := by
  apply every
  intro n
  apply vary_canc hq _ hd
  apply ready_aug hq h0
  rw [← map_pow,← map_pow]
  exact entry_left _ _

theorem axes_canc [Countable R] [IsNoetherianRing A] {q : TT R A →+* E} (hq : Function.Surjective q)
    (h0 : Ready q ⊥) (w : A) {t : TT R A} {d : ι → E} (hd : Vary q t d) (i : ι) :
    Usual (fun j => ∀ n : ℕ,
      Canc (q t) (aug (aug ⊥ ((q (leftT R A w))^n)) (d i)) (d j)) := by
  apply every
  intro n
  apply vary_canc hq _ hd
  apply ready_aug hq _ (vary_entry hd i)
  apply ready_aug hq h0
  rw [← map_pow,← map_pow]
  exact entry_left _ _

structure Picks (x y : E) (r l H : ι → E) (a b c d : ι) : Prop where
  hor : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (r a)) (r c)
  ver : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (-l b)) (-l d)
  one : Canc (x*y) (trio (H c) (r a-l b) (r c-l d)) (H a)
  two : Canc (x*y) (aug (aug ⊥ (H c)) (r a-l b)) (r c-l d)

theorem usual_mono {p q : ι → Prop} (hp : Usual p) (h : ∀ i, p i → q i) : Usual q :=
  Set.Countable.mono (fun i hi hip => hi (h i hip)) hp

def Often4 (P : ι → ι → ι → ι → Prop) : Prop :=
  Usual fun c => Usual fun d => Usual fun a => Usual fun b => P a b c d

theorem find_picks [Countable R] [IsNoetherianRing A]
    (q : TT R A →+* E) (hq : Function.Surjective q) (h0 : Ready q ⊥)
    (X Y : A) (r l H : ι → E)
    (hr : Vary q (leftT R A X) r)
    (hl : Vary q (leftT R A Y) (fun b => -l b))
    (hh : Vary q (leftT R A X*leftT R A Y) H)
    (hs : ∀ a, Vary q (leftT R A X*leftT R A Y) (fun b => r a-l b))
    (P : ι → Prop) (Q : ι → ι → Prop) (hp : Usual P) (hq' : ∀ x, Usual (Q x)) :
    Often4 (fun a b c d => P c ∧ P d ∧ Q c a ∧ Q d b ∧ Picks (q (leftT R A X)) (q (leftT R A Y)) r l H a b c d) := by
  refine usual_mono (both hp (axis_canc hq h0 Y hr)) ?_
  rintro c ⟨pc,hc⟩
  have hH := ready_aug hq h0 (vary_entry hh c)
  refine usual_mono (both hp
    (both (axis_canc hq h0 X hl) (vary_canc hq hH (hs c)))) ?_
  rintro d ⟨pd,hd,hd'⟩
  have hH' := ready_aug hq hH (vary_entry (hs c) d)
  refine usual_mono (both (hq' c)
    (both (axes_canc hq h0 Y hr c) (vary_canc hq hH' hh))) ?_
  rintro a ⟨pa,ha,ha'⟩
  have hH'' := ready_aug hq hH' (vary_entry hh a)
  refine usual_mono (both (hq' d) (both (axes_canc hq h0 X hl d)
    (both (vary_canc hq hH' (hs a)) (vary_canc hq hH'' (hs a))))) ?_
  rintro b ⟨pb,hb,hb',hb''⟩
  refine ⟨pc,pd,pa,pb,fun n => canc_swap (hc n) (ha n),fun n => canc_swap (hd n) (hb n),?_,?_⟩
  · unfold trio
    rw [aug_swap _ (r a-l b) (r c-l d), ← map_mul]
    exact canc_swap ha' hb''
  · rw [← map_mul]
    exact canc_swap hd' hb'

/-- One choice works for every exponent. -/
theorem simultaneous [Uncountable ι] (P : ℕ → ι → ι → ι → ι → Prop)
    (hp : ∀ n, Often4 (P n)) : ∃ a b c d, ∀ n, P n a b c d :=
  (present (every (p := fun n c => Usual fun d => Usual fun a => Usual fun b =>
     P n a b c d) hp)).elim fun c hc =>
  (present (every hc)).elim fun d hd =>
  (present (every hd)).elim fun a ha =>
  (present (every ha)).elim fun b hb => ⟨a,b,c,d,hb⟩

end

end AllOrders
