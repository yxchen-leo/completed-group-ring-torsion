module

public import Transfer

/-!
# Preserving countable sums of cyclic groups under finite-index transfer
-/

@[expose] public section

namespace Survival
noncomputable section
open OMA.S_mo_300445
open scoped TensorProduct
variable {R G H K V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module R V]
variable {A B W I : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]
  {p n m k : ℕ}

def sectionGroup (A : Type) [AddCommGroup A] (n m : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) n).range ⊓ (nsmulAddMonoidHom m).ker

theorem mem_sectionGroup (x : A) :
    x ∈ sectionGroup A n m ↔ (∃ y, n • y = x) ∧ m • x = 0 := Iff.rfl

theorem killed (x : sectionGroup A n m) : m • x = 0 :=
  Subtype.ext (x.property.2 : m • (x : A) = 0)

theorem finite_fiber (H : AddSubgroup A) (f : A →+ B) (hf : (↑(H ⊓ f.ker) : Set A).Finite)
    (x : B) (hx : x ∈ f '' (H : Set A)) : ((H : Set A) ∩ f ⁻¹' {x}).Finite :=
  hx.elim fun a ha => (hf.preimage
      (show Set.InjOn (fun b : A => b - a) _ from sub_left_injective.injOn)).subset
    fun b hb => ⟨H.sub_mem hb.1 ha.1, AddMonoidHom.mem_ker.mpr
      ((map_sub f b a).trans (sub_eq_zero.mpr ((show f b = x from hb.2).trans ha.2.symm)))⟩

/-- Finite p-torsion under a fixed divisibility condition implies finite
p-power torsion at every bounded exponent under the same condition. -/
theorem finite_bounded (h : (sectionGroup A n p : Set A).Finite) (m : ℕ) :
    (sectionGroup A n (p^m) : Set A).Finite :=
  Nat.rec (motive := fun j => (sectionGroup A n (p^j) : Set A).Finite)
    ((Set.finite_singleton (0 : A)).subset fun x hx =>
      (show x = 0 from (one_smul ℕ x).symm.trans hx.2))
    (fun j ih =>
      Set.Finite.of_finite_fibers (nsmulAddMonoidHom p)
        (ih.subset fun _ ⟨x,hx,e⟩ => e ▸
          (show p • x ∈ sectionGroup A n (p^j) from
            ⟨AddSubgroup.nsmul_mem _ hx.1 p,
              (show (p^j) • (p • x) = 0 from (mul_smul (p^j) p x).symm.trans
                ((congrArg (fun r : ℕ => r • x) (pow_succ p j).symm).trans hx.2))⟩))
        (finite_fiber _ _ (h.subset fun _ hx => ⟨hx.1.1,hx.2⟩))) m

theorem section_at {x : I → A} (h : x ∈ sectionGroup (I → A) n m) (i : I) :
    x i ∈ sectionGroup A n m :=
  ⟨h.1.elim fun y hy => ⟨y i, (show n • (y i) = x i from congrFun hy i)⟩,
    (show m • (x i) = 0 from congrFun h.2 i)⟩

theorem finite_product [Finite I] (h : (sectionGroup A n p : Set A).Finite) :
    (sectionGroup (I → A) n p : Set (I → A)).Finite :=
  letI : Finite (sectionGroup A n p) := h
  Finite.of_injective
    (fun x : sectionGroup (I → A) n p =>
      fun i : I => (⟨x.val i,section_at x.property i⟩ : sectionGroup A n p))
    fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))

theorem kill_cyclic (x : ZMod n) : n • x = 0 :=
  (nsmul_eq_mul n x).trans ((congrArg (· * x) (ZMod.natCast_self n)).trans (zero_mul _))

theorem kill_sum (x : ℕ →₀ ZMod n) : n • x = 0 :=
  Finsupp.ext fun i => (Finsupp.smul_apply _ _ _).trans (kill_cyclic (x i))

theorem singles_infinite {l : ℕ} (hn : ¬ m ∣ n*l)
    (u : (ℕ →₀ ZMod m) →+ A) (hu : Function.Injective u) :
    Function.Injective (fun i : ℕ => n • (l • u (Finsupp.single i 1))) :=
  let h : ((n*l : ℕ) : ZMod m) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  let h' : (n*l) • (1 : ZMod m) ≠ 0 :=
    ((nsmul_eq_mul _ _).trans (mul_one _)).trans_ne h
  let e (i : ℕ) : n • (l • u (Finsupp.single i 1)) = u (Finsupp.single i ((n*l) • 1)) :=
    (mul_smul n l _).symm.trans ((map_nsmul u _ _).symm.trans (congrArg u (Finsupp.smul_single _ _ _)))
  fun i j eq => Finsupp.single_left_injective h' (hu ((e i).symm.trans (eq.trans (e j))))

theorem section_infinite {l : ℕ} (hn : ¬ p^m ∣ n*l)
    (u : (ℕ →₀ ZMod (p^m)) →+ A) (hu : Function.Injective u)
    (τ : A →+ B) (π : B →+ A) (h : ∀ z, π (τ z) = l • z) :
    (sectionGroup B n p : Set B).Infinite :=
  let v (i : ℕ) := n • τ (u (Finsupp.single i 1))
  let ev (i : ℕ) : π (v i) = n • (l • u (Finsupp.single i 1)) :=
    (map_nsmul π _ _).trans (congrArg (n • ·) (h _))
  let hinj : Function.Injective v := fun i j he =>
    singles_infinite hn u hu ((ev i).symm.trans ((congrArg π he).trans (ev j)))
  let hk (x : ℕ →₀ ZMod (p^m)) : p^m • (n • τ (u x)) = 0 :=
    (smul_comm _ _ _).trans (congrArg (n • ·)
      ((map_nsmul (τ.comp u) (p^m) x).symm.trans
        ((congrArg (τ.comp u) (kill_sum x)).trans (map_zero _))) |>.trans (smul_zero _))
  fun hh => Set.infinite_range_of_injective hinj ((finite_bounded hh m).subset
    fun _ ⟨i,hi⟩ => hi ▸ (show v i ∈ sectionGroup B n (p^m) from ⟨⟨_,rfl⟩,hk _⟩))

def Copies (A : Type) [AddCommGroup A] (m : ℕ) : Prop :=
  ∃ f : (ℕ →₀ ZMod m) →+ A, Function.Injective f

theorem Copies.map (h : Copies A m) (f : A →+ B) (hf : Function.Injective f) :
    Copies B m := h.elim fun g hg => ⟨f.comp g,hf.comp hg⟩

theorem space_copies [Fact p.Prime] [Infinite A] [Module (ZMod p) A] : Copies A p :=
  let b := Module.Basis.ofVectorSpace (ZMod p) A
  letI : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod p) A) :=
    ⟨fun _h => Infinite.not_finite (Finite.of_injective (fun x : A => fun i => b.repr x i)
        (fun _ _ e => b.repr.injective (Finsupp.ext (congrFun e))))⟩
  let i := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex (ZMod p) A)
  ⟨b.repr.symm.toLinearMap.toAddMonoidHom.comp (Finsupp.embDomain.addMonoidHom i),
   b.repr.symm.injective.comp (Finsupp.embDomain_injective i)⟩

def cyclic (x : A) (h : m • x = 0) : ZMod m →+ A :=
  ZMod.lift m ⟨zmultiplesHom A x, (natCast_zsmul _ _).trans h⟩

theorem cyclic_one (x : A) (h : m • x = 0) : cyclic x h 1 = x :=
  (congrArg (cyclic x h) (Int.cast_one (R := ZMod m)).symm).trans
    ((ZMod.lift_coe m ⟨zmultiplesHom A x, (natCast_zsmul _ _).trans h⟩ 1).trans (one_zsmul _))

def lastDigit (p n : ℕ) : ZMod p →+ ZMod (p*n) :=
  cyclic (n • (1 : ZMod (p*n))) ((mul_smul _ _ _).symm.trans (kill_cyclic _))

theorem lastDigit_one : lastDigit p n 1 = n • (1 : ZMod (p*n)) := cyclic_one _ _

theorem lastDigit_range [NeZero p] [NeZero n] (x : ZMod (p*n)) (h : p • x = 0) :
    ∃ y, lastDigit p n y = x :=
  let hd : p*n ∣ p*x.val := (ZMod.natCast_eq_zero_iff _ _).mp
    ((Nat.cast_mul _ _).trans ((congrArg ((p : ZMod (p*n)) * ·) (ZMod.natCast_zmod_val x)).trans
      ((nsmul_eq_mul _ x).symm.trans h)))
  ((Nat.mul_dvd_mul_iff_left (NeZero.pos p)).mp hd).elim fun y hy =>
    ⟨y • 1, (map_nsmul _ _ _).trans
      ((congrArg (y • ·) lastDigit_one).trans
        ((smul_comm y n _).trans ((mul_smul n y _).symm.trans
          ((congrArg (fun k : ℕ => k • (1 : ZMod (p*n))) hy.symm).trans
            ((nsmul_eq_mul _ _).trans ((mul_one _).trans (ZMod.natCast_zmod_val x)))))))⟩

def lastMap (p n : ℕ) : (ℕ →₀ ZMod p) →+ (ℕ →₀ ZMod (p*n)) :=
  Finsupp.mapRange.addMonoidHom (lastDigit p n)

open Classical in
theorem lastMap_range [NeZero p] [NeZero n] (x : ℕ →₀ ZMod (p*n)) (h : p • x = 0) :
    ∃ y, lastMap p n y = x :=
  let H (i : ℕ) := lastDigit_range (x i) (show p • x i = 0 from DFunLike.congr_fun h i)
  let f : ℕ → ZMod p := fun i => if i ∈ x.support then (H i).choose else 0
  let y := Finsupp.onFinset x.support f (fun _i hi =>
    of_not_not fun e => hi (ite_eq_right e))
  ⟨y,Finsupp.ext fun i =>
    (show lastDigit p n (f i) = x i from
      if hi : i ∈ x.support then
        (congrArg (lastDigit p n) (ite_eq_left hi)).trans (H i).choose_spec
      else (congrArg (lastDigit p n) (ite_eq_right hi)).trans
        ((map_zero _).trans (Finsupp.notMem_support_iff.mp hi).symm))⟩

theorem ext_cyclic [NeZero p] {f g : ZMod p →+ A} (h : f 1 = g 1) : f = g :=
  AddMonoidHom.ext fun x =>
    let e : x.val • (1 : ZMod p) = x := (nsmul_eq_mul _ _).trans
      ((mul_one _).trans (ZMod.natCast_zmod_val _))
    (congrArg f e.symm).trans ((map_nsmul _ _ _).trans ((congrArg (x.val • ·) h).trans
      ((map_nsmul _ _ _).symm.trans (congrArg g e))))

theorem lastMap_one (i : ℕ) : lastMap p n (Finsupp.single i 1) =
    n • (Finsupp.single i 1 : ℕ →₀ ZMod (p*n)) :=
  (Finsupp.mapRange_single (hf := map_zero (lastDigit p n))).trans
    ((congrArg (Finsupp.single i) lastDigit_one).trans (Finsupp.smul_single _ _ _).symm)

theorem lifted_map [NeZero p] (f : (ℕ →₀ ZMod p) →+ sectionGroup A n p) :
    ∃ g : (ℕ →₀ ZMod (p*n)) →+ A, g.comp (lastMap p n) = (sectionGroup A n p).subtype.comp f :=
  let y (i : ℕ) := f (Finsupp.single i 1)
  let x (i : ℕ) := ((mem_sectionGroup _).mp (y i).property).1.choose
  let hx (i : ℕ) : n • x i = (y i : A) :=
    ((mem_sectionGroup _).mp (y i).property).1.choose_spec
  let hk (i : ℕ) : (p*n) • x i = 0 :=
    (mul_smul _ _ _).trans ((congrArg (p • ·) (hx i)).trans (y i).property.2)
  let F (i : ℕ) := cyclic (x i) (hk i)
  let g := Finsupp.liftAddHom F
  ⟨g,Finsupp.addHom_ext' fun i => ext_cyclic
    ((congrArg g (lastMap_one i)).trans ((map_nsmul g _ _).trans
      ((congrArg (n • ·) ((Finsupp.liftAddHom_apply_single F i 1).trans
        (cyclic_one _ _))).trans (hx i))))⟩

theorem detect_injective (f : A →+ B) (hp : ∀ x, p • x = 0 → f x = 0 → x = 0)
    (j : ℕ) (x : A) (hx : p^j • x = 0) (hf : f x = 0) : x = 0 :=
  Nat.rec (motive := fun k => ∀ y : A, p^k • y = 0 → f y = 0 → y = 0)
    (fun y h _ => (one_smul ℕ y).symm.trans h)
    (fun k ih y h hy => hp y
      (ih (p • y) ((mul_smul _ _ _).symm.trans
        ((congrArg (fun r : ℕ => r • y) (pow_succ p k).symm).trans h))
        ((map_nsmul _ _ _).trans ((congrArg (p • ·) hy).trans (smul_zero _)))) hy)
    j x hx hf

theorem injective_lift [NeZero p] (f : (ℕ →₀ ZMod (p*p^k)) →+ A)
    (hf : Function.Injective (f.comp (lastMap p (p^k)))) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr fun x hx => detect_injective f
    (fun y hy h => (lastMap_range y hy).elim fun z hz =>
      let e := (injective_iff_map_eq_zero _).mp hf z ((congrArg f hz).trans h)
      hz.symm.trans ((congrArg (lastMap p (p^k)) e).trans (map_zero _)))
    (k+1) x ((congrArg (fun r : ℕ => r • x) (pow_succ' p k)).trans (kill_sum _)) hx

theorem copies_succ [Fact p.Prime] (h : (sectionGroup A (p^k) p : Set A).Infinite) :
    Copies A (p^(k+1)) :=
  letI : Infinite (sectionGroup A (p^k) p) := ⟨h⟩
  letI := AddCommGroup.zmodModule (killed (A := A) (n := p^k) (m := p))
  (space_copies (A := sectionGroup A (p^k) p) (p := p)).elim fun f hf =>
    (lifted_map f).elim fun g hg =>
      Eq.mp (congrArg (Copies A) (pow_succ' p k).symm)
        ⟨g,injective_lift g (Eq.mpr (congrArg (fun j : (ℕ →₀ ZMod p) →+ A =>
          Function.Injective j) hg) (Subtype.val_injective.comp hf))⟩

theorem index_bound [Fact p.Prime] {l C : ℕ} (hl : l ∣ p^C) :
    ¬ p^(k+1+C) ∣ p^k*l :=
  fun h => Nat.not_succ_le_self (k+C)
    ((Nat.add_right_comm k C 1).le.trans
      ((Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp
        (h.trans ((mul_dvd_mul_left (p^k) hl).trans (dvd_of_eq (pow_add p k C).symm)))))

/-- Section 6.4. The loss is bounded uniformly by the exponent in the index
bound. No choice of a coordinate that works for every input is assumed. -/
theorem survive [Fact p.Prime] [Finite I] {l C a : ℕ} (ha : 0 < a) (hl : l ∣ p^C)
    (u : Copies A (p^(a+C))) (τ : A →+ B) (π : B →+ A) (h : ∀ z, π (τ z) = l • z)
    (e : B ≃+ (I → W)) : Copies W (p^a) := by
  cases a with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ k =>
    exact u.elim fun f hf =>
    copies_succ fun hc =>
      section_infinite (index_bound hl (k := k)) f hf (e.toAddMonoidHom.comp τ)
        (π.comp e.symm.toAddMonoidHom)
        (fun z => (congrArg π (e.symm_apply_apply (τ z))).trans (h z))
        (finite_product hc)

open CompletedMaps
attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

theorem survive_subgroup [Fact p.Prime] [CompactSpace G] [IsTopologicalGroup G]
    (Δ : Subgroup G) (Λ : Subgroup Δ) [Λ.FiniteIndex] (hd : Dense (Δ : Set G))
    {a C : ℕ} (ha : 0 < a) (hl : Λ.index ∣ p^C) (h : Copies (T R Δ) (p^(a+C))) :
    Copies (T R ((Λ.map Δ.subtype).subgroupOf (Λ.map Δ.subtype).topologicalClosure)) (p^a) :=
  letI := Subgroup.fintypeQuotientOfFiniteIndex (H := Λ)
  let U := (Λ.map Δ.subtype).topologicalClosure
  let ho := closure_open Δ Λ hd
  letI := U.quotient_finite_of_isOpen ho
  (inside_of_le _ U ho (Λ.map Δ.subtype).le_topologicalClosure R).elim fun e =>
    survive ha (dvd_trans (dvd_of_eq (Nat.card_eq_fintype_card.symm.trans
      (Subgroup.index_eq_card Λ).symm)) hl) h
      (transfer Δ Λ Quotient.out QuotientGroup.out_eq').toAddMonoidHom
      (CompletedMaps.project Δ _ (below Δ Λ)).toAddMonoidHom
      (project_transfer Δ Λ _ QuotientGroup.out_eq') e.toAddEquiv

theorem from_open [CompactSpace G] [IsTopologicalGroup G] (Γ U : Subgroup G)
    (hd : Dense (Γ : Set G)) (ho : IsOpen (U : Set G))
    (h : Copies (T R (Γ.comap U.subtype)) n) : Copies (T R Γ) n :=
  (open_formula U ho Γ R hd).elim fun e =>
    h.map (e.symm.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.pi fun _ => AddMonoidHom.id _))
      (e.symm.injective.comp fun _ _ he => congrFun he ((1 : G) : G ⧸ U))

end

end Survival
