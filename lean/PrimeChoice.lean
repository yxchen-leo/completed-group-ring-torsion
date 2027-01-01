module

public import IntegralGrid

/-!
# Countable avoidance over a finite ring

Adapt the finite-witness argument of TorsionPlane to power series with
arbitrary finite commutative coefficients. A tuple is recorded by its
functional values. Each coordinate of a new tuple can then be interpolated
separately, even when linear maps from a submodule do not extend.
-/

@[expose] public section

namespace PrimeGrid
open TensorProduct
open PadicBalance (Canc aug trio aug_mem aug_split aug_join aug_mul_unit le_aug canc_mul_unit
  finite_eigen Usual every both present canc_swap aug_swap canc_image comap_aug)

variable {K : Type} [CommRing K] {E : Type} [CommRing E] {ι : Type}

abbrev Series (K : Type) [CommRing K] := MvPowerSeries Bool K
abbrev TT (K : Type) [CommRing K] := TensorProduct K (Series K) (Series K)

local notation "Aq" => Series K

/-- All simultaneous evaluations of the tuple by a coefficient-linear functional. -/
def rows (u : ι → Aq) : Set (ι → K) :=
  Set.range (fun l : Aq →ₗ[K] K => fun i => l (u i))

/-- A coordinatewise interpolation argument. In particular K may have zero divisors. -/
theorem relay {u v : ι → Aq} (h : rows v ⊆ rows u) :
    ∃ T : Aq →ₗ[K] Aq, ∀ i, T (u i) = v i := by
  have pick (d : Bool →₀ ℕ) : ∃ l : Aq →ₗ[K] K, ∀ i, l (u i) = v i d :=
    (h (Set.mem_range_self (f := fun l : Aq →ₗ[K] K => fun i => l (v i))
      (MvPowerSeries.coeff d))).imp fun _ he i => congrFun he i
  choose L hL using pick
  exact ⟨{ toFun := fun z d => L d z
           map_add' := fun x y => MvPowerSeries.ext fun d => (L d).map_add x y
           map_smul' := fun c x => MvPowerSeries.ext fun d => (L d).map_smul c x },
    fun i => MvPowerSeries.ext fun d => hL d i⟩

noncomputable def leftT (K : Type) [CommRing K] : (Series K) →+* TT K :=
  (Algebra.TensorProduct.includeLeft : (Series K) →ₐ[K] (Series K) ⊗[K] (Series K)).toRingHom

noncomputable def rightT (K : Type) [CommRing K] : (Series K) →+* TT K :=
  (Algebra.TensorProduct.includeRight : (Series K) →ₐ[K] (Series K) ⊗[K] (Series K)).toRingHom

noncomputable def deltaT (a b : Aq) : TT K := leftT K a - rightT K b

theorem delta_mul (a b c d : Aq) :
    deltaT a b * (c ⊗ₜ[K] d) = (a*c) ⊗ₜ[K] d - c ⊗ₜ[K] (b*d) := by
  change (a ⊗ₜ[K] (1:Aq) - (1:Aq) ⊗ₜ[K] b) * _ = _
  rw [sub_mul,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul]

def SmallRel (J : Ideal (TT K)) : Prop :=
  ∃ s : Set (Aq × Aq), s.Countable ∧
    (∀ p ∈ s, deltaT p.1 p.2 ∈ J) ∧
    ∀ z ∈ J, ∃ (n : ℕ) (p : Fin n → s) (a b : Fin n → Aq),
      z = ∑ i, deltaT (p i).val.1 (p i).val.2 * (a i ⊗ₜ[K] b i)

theorem small_bot : SmallRel (⊥ : Ideal (TT K)) := by
  refine ⟨∅,Set.countable_empty,by simp,fun z hz => ?_⟩
  exact ⟨0,Fin.elim0,0,0,by simpa using hz⟩

theorem small_aug {J : Ideal (TT K)} (hs : SmallRel J) (u v : Aq) :
    SmallRel (aug J (deltaT u v)) := by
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
  rw [← hp,← Finset.mul_sum,← he,mul_comm (deltaT u v),sub_add_cancel]

noncomputable def rightData {n m : ℕ} {s : Set (Aq × Aq)} (p : Fin m → s) (f : Aq)
    (b : Fin n → Aq) (d : Fin m → Aq) : (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m) → Aq :=
  Sum.elim (Sum.elim b (fun i => f * b i)) (Sum.elim d (fun i => (p i).val.2 * d i))

theorem relay_delta {n m : ℕ} {s : Set (Aq × Aq)} (p : Fin m → s)
    (f g : Aq) (a b b' : Fin n → Aq) (c d d' : Fin m → Aq)
    (he : rows (rightData p f b d) = rows (rightData p g b' d'))
    (h : deltaT f f * (∑ i, a i ⊗ₜ[K] b i) =
      ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[K] d j)) :
    deltaT f g * (∑ i, a i ⊗ₜ[K] b' i) =
      ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[K] d' j) := by
  obtain ⟨L, hL⟩ := relay he.symm.subset
  have e₁ : ∀ i, L (b i) = b' i := fun i => hL (.inl (.inl i))
  have e₂ : ∀ i, L (f * b i) = g * b' i := fun i => hL (.inl (.inr i))
  have e₃ : ∀ j, L (d j) = d' j := fun j => hL (.inr (.inl j))
  have e₄ : ∀ j, L ((p j).val.2 * d j) = (p j).val.2 * d' j :=
    fun j => hL (.inr (.inr j))
  have h' := congrArg (TensorProduct.map (LinearMap.id : Aq →ₗ[K] Aq) L) h
  simp only [Finset.mul_sum,delta_mul,map_sum,map_sub,TensorProduct.map_tmul,
    LinearMap.id_apply,e₁,e₂,e₃,e₄] at h' ⊢
  exact h'

abbrev Kind (K : Type) (n m : ℕ) := Set (((Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)) → K)

def Block (t : TT K) (J : Ideal (TT K)) (f : ι → Aq)
    {s : Set (Aq × Aq)} {n m : ℕ} (p : Fin m → s) (σ : Kind K n m) : Set ι :=
  {i | ∃ (a b : Fin n → Aq) (c d : Fin m → Aq),
     rows (rightData p (f i) b d) = σ ∧
     deltaT (f i) (f i) * (∑ j, a j ⊗ₜ[K] b j) =
       ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[K] d j) ∧
     ∀ r : ℕ, t^r * (∑ j, a j ⊗ₜ[K] b j) ∉ J}

def Apart (t : TT K) (f : ι → Aq) : Prop :=
  ∀ i j, i ≠ j → ∃ n : ℕ, leftT K (f i) - leftT K (f j) ∣ t^n

theorem block_finite [IsNoetherianRing K] {t : TT K} {J : Ideal (TT K)}
    {s : Set (Aq × Aq)} (hs : ∀ p ∈ s, deltaT p.1 p.2 ∈ J)
    {f : ι → Aq} (hf : Apart t f) {n m : ℕ}
    (p : Fin m → s) (σ : Kind K n m) : (Block t J f p σ).Finite := by
  classical
  let I := Block t J f p σ
  have h : ∀ i : I, ∃ (a b : Fin n → Aq) (c d : Fin m → Aq),
      rows (rightData p (f i.val) b d) = σ ∧
      deltaT (f i.val) (f i.val) * (∑ j, a j ⊗ₜ[K] b j) =
        ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[K] d j) ∧
      ∀ r : ℕ, t^r * (∑ j, a j ⊗ₜ[K] b j) ∉ J := fun i => i.property
  choose a b c d H using h
  let q := Ideal.Quotient.mk J
  let φ : I → (Fin n → Aq) → TT K ⧸ J :=
    fun i z => q (∑ j, z j ⊗ₜ[K] b i j)
  refine Set.finite_coe_iff.mp (finite_eigen (q.comp (leftT K)) (q t) a
    (fun i => q (leftT K (f i.val))) (fun i => q (rightT K (f i.val))) φ ?_ ?_ ?_ ?_ ?_)
  · intro i z w
    simp only [φ,Pi.add_apply,add_tmul,Finset.sum_add_distrib,map_add]
  · intro i r z
    change q _ = q (r ⊗ₜ[K] (1 : Aq)) * q _
    rw [← map_mul,Finset.mul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  · intro i j hij
    obtain ⟨r,h⟩ := hf i.val j.val (fun e => hij (Subtype.ext e))
    refine ⟨r,?_⟩
    rw [← map_sub,← map_pow]
    exact map_dvd q h
  · intro i j
    have e := relay_delta p (f j.val) (f i.val) (a j) (b j) (b i) (c j) (d j) (d i)
      ((H j).1.trans (H i).1.symm) (H j).2.1
    have hm : deltaT (f j.val) (f i.val) * (∑ u, a j u ⊗ₜ[K] b i u) ∈ J := by
      rw [e]
      exact J.sum_mem (fun u _ => J.mul_mem_right _ (hs _ (p u).property))
    rw [← map_sub, show rightT K (f i.val) - leftT K (f j.val) =
      -deltaT (f j.val) (f i.val) by rw [deltaT,neg_sub]]
    dsimp only [φ]
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((neg_mul (deltaT (f j.val) (f i.val))
      (∑ u, a j u ⊗ₜ[K] b i u)).symm ▸ J.neg_mem hm)
  · intro i r
    dsimp only [φ]
    rw [← map_pow,← map_mul]
    exact fun e => (H i).2.2 r (Ideal.Quotient.eq_zero_iff_mem.mp e)

theorem exceptional_countable [Finite K] [IsNoetherianRing K] {t : TT K} {J : Ideal (TT K)}
    (hj : SmallRel J) {f : ι → Aq} (hf : Apart t f) :
    {i | ¬ Canc t J (deltaT (f i) (f i))}.Countable := by
  classical
  obtain ⟨s,hc,hs,hz⟩ := hj
  have := hc.to_subtype
  have count : (⋃ (n : ℕ) (m : ℕ) (p : Fin m → s) (σ : Kind K n m),
      Block t J f p σ).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun p => Set.countable_iUnion fun σ =>
        (block_finite hs hf p σ).countable
  refine count.mono ?_
  intro i hi
  change ¬ Canc t J (deltaT (f i) (f i)) at hi
  unfold Canc at hi
  push Not at hi
  obtain ⟨z,h,r⟩ := hi
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  obtain ⟨m,p,c,d,e⟩ := hz _ h
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨p,
    Set.mem_iUnion.mpr ⟨rows (rightData p (f i) b d),a,b,c,d,rfl,e,r⟩⟩⟩⟩

def Ready (q : TT K →+* E) (I : Ideal E) : Prop := SmallRel (I.comap q)

def Entry (q : TT K →+* E) (d : E) : Prop :=
  ∃ (a b : Aq) (u : E), IsUnit u ∧ d = q (deltaT a b) * u

def Vary (q : TT K →+* E) (t : TT K) (d : ι → E) : Prop :=
  ∃ f : ι → Aq, Apart t f ∧ ∀ i, ∃ u : E, IsUnit u ∧ d i = q (deltaT (f i) (f i)) * u

theorem vary_entry {q : TT K →+* E} {t : TT K} {d : ι → E} (h : Vary q t d) (i : ι) :
    Entry q (d i) := by
  obtain ⟨f,_,h⟩ := h
  exact ⟨f i,f i,h i⟩

theorem entry_left (q : TT K →+* E) (x : Aq) : Entry q (q (leftT K x)) :=
  ⟨x,0,1,isUnit_one,by simp [deltaT]⟩

theorem ready_aug {q : TT K →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {d : E} (hi : Ready q I) (he : Entry q d) : Ready q (aug I d) := by
  obtain ⟨a,b,u,hu,rfl⟩ := he
  unfold Ready
  rw [aug_mul_unit _ _ hu,comap_aug hq]
  exact small_aug hi _ _

theorem vary_canc [Finite K] [IsNoetherianRing K] {q : TT K →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {t : TT K} {d : ι → E} (hi : Ready q I) (hd : Vary q t d) :
    Usual (fun i => Canc (q t) I (d i)) := by
  obtain ⟨f,hf,he⟩ := hd
  refine (exceptional_countable hi hf).mono ?_
  intro i hni h
  obtain ⟨u,hu,e⟩ := he i
  apply hni
  rw [e]
  exact canc_mul_unit hu (canc_image hq h)

theorem axis_canc [Finite K] [IsNoetherianRing K] {q : TT K →+* E} (hq : Function.Surjective q)
    (h0 : Ready q ⊥) (w : Aq) {t : TT K} {d : ι → E} (hd : Vary q t d) :
    Usual (fun i => ∀ n : ℕ, Canc (q t) (aug ⊥ ((q (leftT K w))^n)) (d i)) := by
  apply every
  intro n
  apply vary_canc hq _ hd
  apply ready_aug hq h0
  rw [← map_pow,← map_pow]
  exact entry_left _ _

theorem axes_canc [Finite K] [IsNoetherianRing K] {q : TT K →+* E} (hq : Function.Surjective q)
    (h0 : Ready q ⊥) (w : Aq) {t : TT K} {d : ι → E} (hd : Vary q t d) (i : ι) :
    Usual (fun j => ∀ n : ℕ,
      Canc (q t) (aug (aug ⊥ ((q (leftT K w))^n)) (d i)) (d j)) := by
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

theorem usual_of {P Q : ι → Prop} (h : Usual P) (k : ∀ i, P i → Q i) : Usual Q :=
  h.mono (fun i hi hp => hi (k i hp))

theorem simultaneous [Uncountable ι] (P : ℕ → ι → ι → ι → ι → Prop)
    (h : ∀ n, Usual (fun c => Usual (fun d => Usual (fun a =>
      Usual (fun b => P n a b c d))))) :
    ∃ a b c d, ∀ n, P n a b c d := by
  obtain ⟨c,hc⟩ := present (every h)
  obtain ⟨d,hd⟩ := present (every hc)
  obtain ⟨a,ha⟩ := present (every hd)
  obtain ⟨b,hb⟩ := present (every ha)
  exact ⟨a,b,c,d,hb⟩

theorem generic_picks [Finite K] [IsNoetherianRing K]
    (q : TT K →+* E) (hq : Function.Surjective q) (h0 : Ready q ⊥)
    (X Y : Aq) (r l H : ι → E)
    (hr : Vary q (leftT K X) r)
    (hl : Vary q (leftT K Y) (fun b => -l b))
    (hh : Vary q (leftT K X*leftT K Y) H)
    (hs : ∀ a, Vary q (leftT K X*leftT K Y) (fun b => r a-l b))
    (P : ι → Prop) (Q : ι → ι → Prop) (hp : Usual P) (hq' : ∀ x, Usual (Q x)) :
    Usual (fun c => Usual (fun d => Usual (fun a => Usual (fun b =>
      P c ∧ P d ∧ Q c a ∧ Q d b ∧ Picks (q (leftT K X)) (q (leftT K Y)) r l H a b c d)))) := by
  apply usual_of (both hp (axis_canc hq h0 Y hr))
  rintro c ⟨pc,hc⟩
  have hH := ready_aug hq h0 (vary_entry hh c)
  apply usual_of (both hp
    (both (axis_canc hq h0 X hl) (vary_canc hq hH (hs c))))
  rintro d ⟨pd,hd,hd'⟩
  have hH' := ready_aug hq hH (vary_entry (hs c) d)
  apply usual_of (both (hq' c)
    (both (axes_canc hq h0 Y hr c) (vary_canc hq hH' hh)))
  rintro a ⟨pa,ha,ha'⟩
  have hH'' := ready_aug hq hH' (vary_entry hh a)
  apply usual_of (both (hq' d) (both (axes_canc hq h0 X hl d)
    (both (vary_canc hq hH' (hs a)) (vary_canc hq hH'' (hs a)))))
  rintro b ⟨pb,hb,hb',hb''⟩
  refine ⟨pc,pd,pa,pb,fun n => canc_swap (hc n) (ha n),fun n => canc_swap (hd n) (hb n),?_,?_⟩
  · unfold trio
    rw [aug_swap _ (r a-l b) (r c-l d), ← map_mul]
    exact canc_swap ha' hb''
  · rw [← map_mul]
    exact canc_swap hd' hb'

end PrimeGrid
