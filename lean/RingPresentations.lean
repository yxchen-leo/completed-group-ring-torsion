module

public import SeriesFlat

/-!
# Universal algebraic tensor presentations and reduction
-/

@[expose] public section

namespace RingBalance
noncomputable section
open scoped TensorProduct
open AllOrders OMA.S_mo_300445
variable {A E F T D : Type} [CommRing A] [CommRing E] [CommRing F] [CommRing T] [CommRing D]

variable {l r : A →+* E} {u v : A →+* F}

def Generated (l r : A →+* E) : Prop :=
  ∀ {T : Type} [CommRing T] (f g : E →+* T),
    (∀ a, f (l a) = g (l a)) → (∀ a, f (r a) = g (r a)) → f = g

def Factors (l r : A →+* E) (u v : A →+* F) : Prop :=
  ∃ f : E →+* F, (∀ a, f (l a) = u a) ∧ (∀ a, f (r a) = v a)

theorem compare (hl : Generated l r) (hu : Generated u v)
    (h : Factors l r u v) (k : Factors u v l r) :
    ∃ f : E ≃+* F, (∀ a, f (l a) = u a) ∧ (∀ a, f (r a) = v a) :=
  h.elim fun f hf => k.elim fun g hg =>
    ⟨RingEquiv.ofRingHom f g
      (hu _ _ (fun a => (congrArg f (hg.1 a)).trans (hf.1 a))
              (fun a => (congrArg f (hg.2 a)).trans (hf.2 a)))
      (hl _ _ (fun a => (congrArg g (hf.1 a)).trans (hg.1 a))
              (fun a => (congrArg g (hf.2 a)).trans (hg.2 a))),hf⟩

theorem Generated.quotient (h : Generated l r) (I : Ideal E) :
    Generated ((Ideal.Quotient.mk I).comp l) ((Ideal.Quotient.mk I).comp r) :=
  fun f g hl hr => Ideal.Quotient.ringHom_ext (I := I) (f := f) (g := g) (h _ _ hl hr)

theorem Generated.reindex (h : Generated l r) {q : D →+* A} (hq : Function.Surjective q) :
    Generated (l.comp q) (r.comp q) :=
  fun f g hl hr => h f g (fun x => (hq x).elim fun a e => e ▸ hl a)
    (fun x => (hq x).elim fun a e => e ▸ hr a)

section Tensor

variable (D A : Type) [CommRing D] [CommRing A] [Algebra D A]

def lft : A →+* A ⊗[D] A :=
  (Algebra.TensorProduct.includeLeft (S := D)).toRingHom

def rgt : A →+* A ⊗[D] A :=
  Algebra.TensorProduct.includeRight.toRingHom

theorem balanced (d : D) : lft D A (algebraMap D A d) = rgt D A (algebraMap D A d) :=
  (Algebra.TensorProduct.includeLeft (S := D) (R := D) (A := A) (B := A) |>.commutes d).trans
    (Algebra.TensorProduct.includeRight.commutes d).symm

theorem pure (a b : A) : a ⊗ₜ[D] b = lft D A a * rgt D A b :=
  (Algebra.TensorProduct.tmul_mul_tmul (R := D) a 1 1 b).trans
    (congrArg₂ (fun x y : A => x ⊗ₜ[D] y) (mul_one a) (one_mul b)) |>.symm

theorem generated : Generated (lft D A) (rgt D A) :=
  fun f g hl hr => RingHom.ext fun t =>
    TensorProduct.inductionOn (motive := fun z => f z = g z) t
      (fun x y => (congrArg f (pure D A x y)).trans ((map_mul _ _ _).trans
        ((congrArg₂ (· * ·) (hl x) (hr y)).trans
          ((map_mul _ _ _).symm.trans (congrArg g (pure D A x y).symm)))))
      (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm))

end Tensor

theorem of_agree (D : Type) [CommRing D] [Algebra D A]
    (h : ∀ d : D, l (algebraMap D A d) = r (algebraMap D A d)) :
    Factors (lft D A) (rgt D A) l r :=
  letI := (l.comp (algebraMap D A)).toAlgebra
  let L : A →ₐ[D] E := { l with commutes' := fun _ => rfl }
  let R : A →ₐ[D] E := { r with commutes' := fun d => (h d).symm }
  ⟨(Algebra.TensorProduct.lift L R (fun _ _ => Commute.all _ _)).toRingHom,
    fun a => (congrArg (L a * ·) (map_one R)).trans (mul_one _),
    fun a => (congrArg (· * R a) (map_one L)).trans (one_mul _)⟩

theorem Factors.reindex (h : Factors l r u v) (q : D →+* A) :
    Factors (l.comp q) (r.comp q) (u.comp q) (v.comp q) :=
  h.elim fun f hf => ⟨f,fun a => hf.1 (q a),fun a => hf.2 (q a)⟩

theorem Factors.kill (h : Factors l r u v) (s : Set E)
    (hs : ∀ f : E →+* F, (∀ a, f (l a) = u a) → (∀ a, f (r a) = v a) → ∀ x ∈ s, f x = 0) :
    Factors ((Ideal.Quotient.mk (Ideal.span s)).comp l)
      ((Ideal.Quotient.mk (Ideal.span s)).comp r) u v :=
  h.elim fun f hf =>
    let hk : Ideal.span s ≤ RingHom.ker f :=
      Ideal.span_le.mpr fun x hx => RingHom.mem_ker.mpr (hs f hf.1 hf.2 x hx)
    ⟨Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (hk hx)),hf⟩

def Agree (l r : A →+* E) (s : Set A) : Prop := ∀ x ∈ s, l x = r x

structure Presents (l r : A →+* E) (s : Set A) : Prop where
  generates : Generated l r
  same : Agree l r s
  lift : ∀ {T : Type} [CommRing T] (f g : A →+* T), Agree f g s → Factors l r f g

theorem canonical (D A : Type) [CommRing D] [CommRing A] [Algebra D A] :
    Presents (lft D A) (rgt D A) (Set.range (algebraMap D A)) :=
  ⟨generated _ _,fun _ ⟨d,e⟩ => e ▸ balanced D A d,fun _ _ h =>
    of_agree D fun d => h _ (Set.mem_range_self d)⟩

theorem Presents.equiv {s : Set A} (h : Presents l r s) (k : Presents u v s) :
    ∃ f : E ≃+* F, (∀ a, f (l a) = u a) ∧ (∀ a, f (r a) = v a) :=
  compare h.generates k.generates (h.lift _ _ k.same) (k.lift _ _ h.same)

theorem Presents.change {s t : Set A} (h : Presents l r s)
    (hs : Agree l r t) (hk : ∀ {B : Type} [CommRing B] (a b : A →+* B), Agree a b t → Agree a b s) :
    Presents l r t :=
  ⟨h.generates,hs,fun a b he => h.lift _ _ (hk a b he)⟩

theorem Presents.rename {s : Set A} (h : Presents l r s) (q : D ≃+* A) :
    Presents (l.comp q.toRingHom) (r.comp q.toRingHom) (q ⁻¹' s) :=
  ⟨Generated.reindex h.generates (q := q.toRingHom) q.surjective,
   fun _ hx => h.same _ hx, fun a b ha =>
    let h' := h.lift (a.comp q.symm.toRingHom) (b.comp q.symm.toRingHom)
      (fun x hx => ha _ (show q (q.symm x) ∈ s from (q.apply_symm_apply x).symm ▸ hx))
    h'.elim fun f hf => ⟨f,
      fun x => (hf.1 (q x)).trans (congrArg a (q.symm_apply_apply _)),
      fun x => (hf.2 (q x)).trans (congrArg b (q.symm_apply_apply _))⟩⟩

def rel (l r : A →+* E) (t : Set A) : Ideal E :=
  Ideal.span ((fun x => l x - r x) '' t)

theorem Presents.add {s : Set A} (h : Presents l r s) (t : Set A) :
    Presents ((Ideal.Quotient.mk (rel l r t)).comp l)
      ((Ideal.Quotient.mk (rel l r t)).comp r) (s ∪ t) :=
  ⟨Generated.quotient h.generates _, fun x hx =>
    hx.elim (fun hs => congrArg (Ideal.Quotient.mk _) (h.same x hs))
      (fun ht => Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨x,ht,rfl⟩)),
    fun a b hab => (h.lift a b (fun x hx => hab x (Or.inl hx))).kill _
      fun f hf hg _ ⟨x,hx,e⟩ =>
        e ▸ (map_sub f _ _).trans ((congrArg₂ (· - ·) (hf x) (hg x)).trans
          (sub_eq_zero.mpr (hab x (Or.inr hx))))⟩

theorem transfer_ideal {J : Ideal E}
    (I : Ideal E) (hJ : I = J)
    (t : Set A) (ht : Presents ((Ideal.Quotient.mk J).comp l)
      ((Ideal.Quotient.mk J).comp r) t) :
    Presents ((Ideal.Quotient.mk I).comp l) ((Ideal.Quotient.mk I).comp r) t :=
  hJ.symm ▸ ht

theorem descend (q : A →+* D) (hq : Function.Surjective q) {s : Set A}
    {a b : D →+* F} (H : Presents a b (q '' s)) (hl : RingHom.ker q ≤ RingHom.ker l)
    (hr : RingHom.ker q ≤ RingHom.ker r) (h : Agree l r s) :
    Factors (a.comp q) (b.comp q) l r :=
  let L := q.liftOfSurjective hq ⟨l,hl⟩
  let R := q.liftOfSurjective hq ⟨r,hr⟩
  let hL (x) : L (q x) = l x := q.liftOfSurjective_comp_apply hq _ _
  let hR (x) : R (q x) = r x := q.liftOfSurjective_comp_apply hq _ _
  (H.lift L R (fun _ ⟨x,hx,e⟩ => e ▸
    (hL x).trans ((h x hx).trans (hR x).symm))).elim fun f hf =>
      ⟨f,fun x => (hf.1 (q x)).trans (hL x),fun x => (hf.2 (q x)).trans (hR x)⟩

theorem kill_nat (g : E →+* F) (n : ℕ) (h : (n : F) = 0) (x : E)
    (hx : x ∈ ({(n : E)} : Set E)) : g x = 0 :=
  (congrArg g (Set.mem_singleton_iff.mp hx)).trans ((map_natCast _ _).trans h)

theorem quotient_nat (A : Type) [CommRing A] (n : ℕ) :
    (n : A ⧸ Ideal.span ({(n : A)} : Set A)) = 0 :=
  (map_natCast (Ideal.Quotient.mk _) n).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

theorem reduce_equiv {s : Set A} (h : Presents l r s)
    {q : A →+* D} (hq : Function.Surjective q) (n : ℕ)
    (hk : RingHom.ker q = Ideal.span ({(n : A)} : Set A))
    {a b : D →+* F} (H : Presents a b (q '' s)) :
    ∃ f : (E ⧸ Ideal.span ({(n : E)} : Set E)) ≃+* F,
      (∀ x, f (Ideal.Quotient.mk _ (l x)) = a (q x)) ∧
      (∀ x, f (Ideal.Quotient.mk _ (r x)) = b (q x)) :=
  let I := Ideal.span ({(n : E)} : Set E)
  let w := Ideal.Quotient.mk I
  let hz : (n : F) = 0 := (map_natCast (a.comp q) n).symm.trans
    ((congrArg a (RingHom.mem_ker.mp
      (hk.symm ▸ (show (n : A) ∈ Ideal.span ({(n : A)} : Set A) from
        Ideal.subset_span rfl)))).trans (map_zero a))
  let he (g : A →+* E) : RingHom.ker q ≤ RingHom.ker (w.comp g) :=
    hk.le.trans (Ideal.span_le.mpr fun x hx => RingHom.mem_ker.mpr
      (kill_nat (w.comp g) n (quotient_nat E n) x hx))
  compare (Generated.quotient h.generates I) (Generated.reindex H.generates hq)
    ((h.lift (a.comp q) (b.comp q) (fun x hx => H.same _ ⟨x,hx,rfl⟩)).kill _
      fun f _ _ => kill_nat f n hz)
    (descend q hq H (he l) (he r) fun x hx => congrArg w (h.same x hx))

end

end RingBalance
