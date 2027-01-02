module

public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Finite.Basic

/-!
A minimal polynomial relation has a nonvanishing partial derivative.
Coordinate derivations on the ambient field detect all but one variable.
A derivation on the smaller field detects the remaining variable,
recovering one more algebraically independent element.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open MvPolynomial
variable {ι k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivative_lt {P : MvPolynomial ι k} {i : ι} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨m,hm,he⟩ :=
    Finset.exists_mem_eq_sup _ (support_nonempty.mpr h) Finsupp.degree
  change (pderiv i P).totalDegree = Finsupp.degree m at he
  rw [he]
  rw [mem_support_iff,coeff_pderiv] at hm
  have hl := le_totalDegree (mem_support_iff.mpr (mul_ne_zero_iff.mp hm).1)
  change Finsupp.degree (m + Finsupp.single i 1) ≤ P.totalDegree at hl
  rwa [map_add,Finsupp.degree_single] at hl

theorem derivative_ne_zero (p : ℕ) [CharP k p] {P : MvPolynomial ι k} {i : ι}
    {σ : ι →₀ ℕ} (h : σ ∈ P.support) (hn : ¬ p ∣ σ i) : pderiv i P ≠ 0 := by
  classical
  have hi : σ i ≠ 0 := by rintro he; exact hn (he.symm ▸ dvd_zero p)
  let m := σ - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = σ := Finsupp.sub_add_single_one_cancel hi
  have he : (m i : k) + 1 = (σ i : k) := by
    simpa using congrArg (fun f : ι →₀ ℕ => (f i : k)) hm
  have h' : m ∈ (pderiv i P).support := by
    rw [mem_support_iff,coeff_pderiv,hm,he]
    exact mul_ne_zero (mem_support_iff.mp h) (mt (CharP.cast_eq_zero_iff k p _).mp hn)
  exact support_nonempty.mp ⟨_,h'⟩

theorem independent_of_stable_ker (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP K p] (a : ι → K)
    (h : ∀ P : MvPolynomial ι k, aeval a P = 0 → ∀ i, aeval a (pderiv i P) = 0) :
    AlgebraicIndependent k a := by
  classical
  have H : ∀ s : Finset K, LinearIndepOn k id (s : Set K) → LinearIndepOn k (fun x => x ^ p) (s : Set K) := by
    intro s hs
    apply hs.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius K p).toAddMonoidHom <;>
      simp [frobenius_def,Algebra.smul_def,mul_pow,← map_pow,frobeniusEquiv_symm_pow]
  by_contra hn
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨Q,hQ,hQ'⟩ := hn
  have hex : ∃ d : ℕ, ∃ P : MvPolynomial ι k, P ≠ 0 ∧ aeval a P = 0 ∧ P.totalDegree = d :=
    ⟨_,Q,hQ',hQ,rfl⟩
  obtain ⟨P,hP,hPa,hd⟩ := Nat.find_spec hex
  have hm (R : MvPolynomial ι k) (hr : R ≠ 0) (hra : aeval a R = 0) :
      P.totalDegree ≤ R.totalDegree := hd ▸ Nat.find_min' hex ⟨R,hr,hra,rfl⟩
  obtain ⟨i,σ,hσ,hσ'⟩ :=
    exists_mem_support_not_dvd_of_forall_totalDegree_le p hp.out H hm hP hPa
  have hi := derivative_ne_zero p hσ hσ'
  exact (derivative_lt hi).not_ge (hm _ hi (h P hPa i))

variable {F C : Type} [Field F] [Field C] [Algebra C F] [Fintype ι]

theorem chain_rule (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) K]
    (f : K →+* F) (D : Derivation C F F) (a : ι → K) (P : MvPolynomial ι (ZMod p)) :
    D (f (aeval a P)) = ∑ i, f (aeval a (pderiv i P)) * D (f (a i)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp
    rw [← ZMod.natCast_zmod_val c,map_natCast,map_natCast,Derivation.map_natCast]
  | add u v hu hv => simp only [map_add,hu,hv,add_mul,Finset.sum_add_distrib]
  | mul_X P j ih =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,map_add,pderiv_X,add_mul,
      Finset.sum_add_distrib,Pi.single_apply]
    rw [ih,Finset.mul_sum]
    simp [← mul_assoc]

abbrev NilDer (p : ℕ) (C F : Type) [Field C] [Field F] [Algebra C F] :=
  {D : Derivation C F F // ∀ x, (D : F → F)^[p] x = 0}

def form (p : ℕ) (C : Type) [Field C] [Algebra C F] (x : F) : NilDer p C F → F :=
  fun d => d.val x / x

theorem form_powers (p : ℕ) [CharP F p] (d : NilDer p C F) (y : F) : d.val (y^p) = 0 := by
  rw [Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,smul_eq_mul,zero_mul]

theorem independent_with_loss (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (C : Type) [Field C] [Algebra C F] (E : Subfield F) [Algebra (ZMod p) E]
    (a : E) (ha : ∃ y : F, y^p = a.val)
    (D : Derivation (ZMod p) E E) (hD : D a = 1) (v : ι → E)
    (hv : LinearIndependent E (fun i => form p C (v i).val)) :
    AlgebraicIndependent (ZMod p) (fun i : Option ι => i.elim a v) := by
  classical
  let t := fun i : Option ι => i.elim a v
  apply independent_of_stable_ker (k := ZMod p) p t
  intro P hP
  let c := fun i => aeval t (pderiv i P)
  have hne (i : ι) : (v i).val ≠ 0 := by
    intro he
    apply hv.ne_zero i
    funext j
    simp [form,he]
  have hz : ∑ i, (c (some i) * v i) • form p C (v i).val = 0 := by
    funext j
    have h := chain_rule p E.subtype j.val t P
    rw [show aeval t P = 0 from hP,map_zero,map_zero,Fintype.sum_option] at h
    have h' : j.val (a.val) = 0 := by
      obtain ⟨y,hy⟩ := ha
      rw [← hy,form_powers p]
    change 0 = (c none).val * j.val (a.val) +
      ∑ i, (c (some i)).val * j.val (v i).val at h
    rw [h',mul_zero,zero_add] at h
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
    change (c (some i)).val * (v i).val * (j.val (v i).val / (v i).val) = _
    rw [mul_assoc,mul_div_cancel₀ _ (hne i)]
  have he (i : ι) : c (some i) = 0 :=
    (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hz i)).resolve_right
      (fun e => hne i (congrArg Subtype.val e))
  rintro (_|i)
  · have hh := chain_rule p (RingHom.id E) D t P
    rw [show aeval t P = 0 from hP,map_zero,map_zero,Fintype.sum_option] at hh
    change 0 = c none * D a + ∑ i, c (some i) * D (v i) at hh
    simpa only [he,hD,mul_one,zero_mul,Finset.sum_const_zero,add_zero] using hh.symm
  exact he i

end CurveDescent
end
