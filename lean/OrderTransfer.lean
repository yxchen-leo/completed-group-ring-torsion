module

public import TensorUniversal
public import Mathlib.Algebra.Module.ZMod

/-!
Lifting an independent family from a p-torsion layer and preserving the desired
orders through a transfer of bounded index and finite multiplicity.
-/

@[expose] public section

namespace OrderTransfer

variable {M N I : Type} [AddCommGroup M] [AddCommGroup N]
variable (p a : ℕ) [hp : Fact p.Prime]

/-- Elements with an (a-1)-fold p-root killed by p. -/
def layer (N : Type) [AddCommGroup N] : AddSubgroup N where
  carrier := {y | p • y = 0 ∧ ∃ x, (p^(a-1) : ℕ) • x = y}
  zero_mem' := ⟨smul_zero _,0,smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨h,x,rfl⟩ ⟨k,y,rfl⟩
    exact ⟨by rw [smul_add,h,k,zero_add],x+y,smul_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨h,x,rfl⟩
    exact ⟨by rw [smul_neg,h,neg_zero],-x,smul_neg _ _⟩

omit hp in
theorem finite_layers (h : Finite (layer p a N)) (k : ℕ) :
    {y : N | (p^k : ℕ) • y = 0 ∧ ∃ x, (p^(a-1) : ℕ) • x = y}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton 0).subset ?_
    intro y hy
    simpa using hy.1
  | succ k ih =>
    apply Set.Finite.of_finite_fibers (fun y : N => p • y)
    · refine ih.subset ?_
      rintro _ ⟨_,⟨he,x,rfl⟩,rfl⟩
      rw [pow_succ,mul_smul] at he
      exact ⟨he,p • x,smul_comm _ _ _⟩
    rintro _ ⟨_,⟨_,x,rfl⟩,rfl⟩
    have hf : (layer p a N : Set N).Finite := Set.finite_coe_iff.mp h
    refine (hf.image (fun z => z + (p^(a-1) : ℕ) • x)).subset ?_
    rintro y ⟨⟨_,v,hv⟩,hy⟩
    change p • y = p • ((p^(a-1) : ℕ) • x) at hy
    refine ⟨y - (p^(a-1) : ℕ) • x,⟨?_,v-x,?_⟩,sub_add_cancel _ _⟩
    · rw [smul_sub,hy,sub_self]
    · rw [smul_sub,hv]

omit hp in
theorem detect_infinite [Finite I] (e : ℕ) (u : ℕ → I → N)
    (hu : ∀ n, (p^e : ℕ) • u n = 0)
    (hin : Function.Injective (fun n => (p^(a-1) : ℕ) • u n)) :
    Infinite (layer p a N) := by
  refine ⟨fun h => ?_⟩
  let S := {y : N | (p^e : ℕ) • y = 0 ∧ ∃ x, (p^(a-1) : ℕ) • x = y}
  have : Finite S := (finite_layers p a h e).to_subtype
  have hv (n) (i : I) : ((p^(a-1) : ℕ) • u n) i ∈ S := by
    refine ⟨?_,u n i,rfl⟩
    change (p^e : ℕ) • ((p^(a-1) : ℕ) • u n i) = 0
    rw [smul_comm,← Pi.smul_apply (p^e : ℕ) (u n) i,hu,Pi.zero_apply,smul_zero]
  let v : ℕ → I → S := fun n i => ⟨_,hv n i⟩
  have hi : Function.Injective v :=
    fun x y he => hin (funext fun i => congrArg Subtype.val (congrFun he i))
  exact Infinite.not_finite (Finite.of_injective v hi)

theorem independent [Infinite (layer p a N)] :
    let := AddCommGroup.zmodModule (n := p)
      (fun x : layer p a N => Subtype.ext x.property.1)
    ∃ v : ℕ → layer p a N, LinearIndependent (ZMod p) v := by
  let := AddCommGroup.zmodModule (n := p)
    (fun x : layer p a N => Subtype.ext x.property.1)
  let b := Module.Basis.ofVectorSpace (ZMod p) (layer p a N)
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod p) (layer p a N)) := by
    refine ⟨fun h => ?_⟩
    let := Module.Finite.of_basis b
    exact Infinite.not_finite (α := layer p a N) (Module.finite_of_finite (ZMod p))
  let i := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex (ZMod p) (layer p a N))
  exact ⟨_,b.linearIndependent.comp i i.injective⟩

omit hp in
theorem injective_on_socle {G : Type} [AddCommGroup G] (g : G →+ N)
    (h : ∀ x, g x = 0 → p • x = 0 → x = 0) (hk : ∀ x : G, (p^a : ℕ) • x = 0) :
    Function.Injective g := by
  have aux (k : ℕ) (x : G) (hx : g x = 0) (hz : (p^k : ℕ) • x = 0) : x = 0 := by
    induction k generalizing x with
    | zero => simpa using hz
    | succ k ih =>
      rw [pow_succ,mul_smul] at hz
      exact h x hx (ih _ (by rw [map_nsmul,hx,smul_zero]) hz)
  exact (injective_iff_map_eq_zero g).mpr fun x hx => aux a x hx (hk x)

theorem lift_layer (ha : 0 < a) [Infinite (layer p a N)] :
    ∃ g : (ℕ →₀ ZMod (p^a)) →+ N, Function.Injective g := by
  let := AddCommGroup.zmodModule (n := p)
    (fun x : layer p a N => Subtype.ext x.property.1)
  obtain ⟨v,hv⟩ := independent (N := N) p a
  choose z hz using fun n => (v n).property.2
  have he : p^a = p^(a-1)*p := by rw [← pow_succ,Nat.sub_add_cancel ha]
  have h₀ (n) : (p^a : ℕ) • z n = 0 := by
    rw [he,mul_comm,mul_smul,hz]
    exact (v n).property.1
  let f (n : ℕ) : ZMod (p^a) →+ N :=
    ZMod.lift _ ⟨zmultiplesHom N (z n),by
      simpa only [zmultiplesHom_apply,natCast_zsmul] using h₀ n⟩
  have eval (n) (c : ZMod (p^a)) : f n c = c.val • z n := by
    have hn : ((c.val : ℤ) : ZMod (p^a)) = c :=
      (Int.cast_natCast _).trans (ZMod.natCast_zmod_val c)
    conv_lhs => rw [← hn]
    simp only [f,ZMod.lift_coe,zmultiplesHom_apply,natCast_zsmul]
  refine ⟨Finsupp.liftAddHom f,injective_on_socle p a _ ?_ ?_⟩
  · intro x hx hp₀
    have hc (n) : p^(a-1) ∣ (x n).val := by
      have ht : p • x n = 0 := DFunLike.congr_fun hp₀ n
      have hd : p^a ∣ (x n).val*p := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
          mul_comm,← nsmul_eq_mul,ht]
      apply Nat.dvd_of_mul_dvd_mul_left hp.out.pos
      rw [mul_comm p (_ ^ _),← he,mul_comm p ((x n).val)]
      exact hd
    choose c h using hc
    have eq : ∑ n ∈ x.support, (c n : ZMod p) • v n = 0 := by
      apply (layer p a N).subtype_injective
      simp only [Finsupp.liftAddHom_apply,Finsupp.sum,eval,h,mul_comm (p^(a-1)),
        mul_smul,hz] at hx
      simp only [map_sum,Nat.cast_smul_eq_nsmul,map_nsmul,map_zero]
      exact hx
    have hzero := linearIndependent_iff'.mp hv x.support _ eq
    ext n
    by_cases hn : n ∈ x.support
    · obtain ⟨d,hd⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hzero n hn)
      have h₁ := h n
      rw [hd,← mul_assoc,← he] at h₁
      rw [← ZMod.natCast_zmod_val (x n),h₁,Nat.cast_mul,ZMod.natCast_self,zero_mul]
      rfl
    exact Finsupp.notMem_support_iff.mp hn
  · intro x
    ext n
    simp only [Finsupp.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Finsupp.zero_apply]

/-- The loss from transfer can be absorbed by adding C to the starting
exponent, even when the transferred module is a finite product. -/
theorem survive [Finite I] (ha : 0 < a) (C l : ℕ) (hl : l ∣ p^C)
    (f : ((ℕ × ℕ) →₀ ZMod (p^(a+C))) →+ M) (hf : Function.Injective f)
    (T : M →+ (I → N)) (π : (I → N) →+ M) (ht : ∀ x, π (T x) = l • x) :
    ∃ g : (ℕ →₀ ZMod (p^a)) →+ N, Function.Injective g := by
  obtain ⟨d,hd⟩ := hl
  let z (i : ℕ) : ((ℕ × ℕ) →₀ ZMod (p^(a+C))) := Finsupp.single (i,0) 1
  let u (i : ℕ) := d • T (f (z i))
  have h₀ (n) : (p^(a+C) : ℕ) • u n = 0 := by
    have hz : (p^(a+C) : ℕ) • z n = 0 := by
      ext j
      simp only [Finsupp.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Finsupp.zero_apply]
    unfold u
    rw [smul_comm,← map_nsmul T (p^(a+C) : ℕ),← map_nsmul f,hz,map_zero,map_zero,smul_zero]
  have hin : Function.Injective (fun n => (p^(a-1) : ℕ) • u n) := by
    intro i j he
    have e := congrArg π he
    simp only [u,map_nsmul,ht,← mul_smul,mul_assoc,mul_comm d l,← hd,← pow_add] at e
    rw [← map_nsmul,← map_nsmul,hf.eq_iff] at e
    by_contra hij
    have hu := DFunLike.congr_fun e (i,0)
    have hne : ((p^(a-1+C) : ℕ) : ZMod (p^(a+C))) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
      omega
    exact hne (by simpa [z,hij,nsmul_eq_mul] using hu)
  have := detect_infinite p a (a+C) u h₀ hin
  exact lift_layer p a ha


omit hp in
theorem index_bound (b d : ℕ)
    (q : (Fin (6*d) → ZMod (p^(b+2))) →+ M) (hq : Function.Surjective q) :
    Nat.card M ∣ p^(6*d*(b+2)) := by
  have h := q.ker.index_dvd_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hq,
    Nat.card_congr (AddSubgroup.topEquiv (G := M)).toEquiv,
    Nat.card_fun,Nat.card_fin,Nat.card_zmod,← pow_mul,mul_comm (b+2)] at h
  exact h

end OrderTransfer
