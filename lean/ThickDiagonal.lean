module

public import CechSupport
public import SeriesFlat
public import Mathlib.RingTheory.Regular.Flat

/-!
Regular pairs in power series and in the two-factor polynomial tensor.
Both restrictions to every rectangular thickening agree there. Multiplication
gives the explicit diagonal isomorphism, over an arbitrary commutative
coefficient ring including all reductions of the p-adic integers.
-/

@[expose] public section
noncomputable section
namespace Support

open RingTheory.Sequence
open scoped Pointwise
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
variable {x y : R}

theorem quotient_zero (t : P) :
    (Submodule.Quotient.mk t : QuotSMulTop x P) = 0 ↔ ∃ u : P, x • u = t := by
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem regular_iff :
    IsWeaklyRegular P [x,y] ↔ IsSMulRegular P x ∧ Middle P x y := by
  rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
  apply and_congr_right
  intro hx
  constructor
  · intro hy u v hv
    have h : (Submodule.Quotient.mk u : QuotSMulTop x P) = 0 := by
      apply hy
      change y • _ = y • _
      rw [smul_zero,← Submodule.Quotient.mk_smul]
      exact (quotient_zero _).mpr ⟨v,hv⟩
    obtain ⟨t,rfl⟩ := (quotient_zero u).mp h
    exact ⟨t,rfl,hx (hv.trans (smul_comm _ _ _))⟩
  intro mid a b h
  obtain ⟨u,hu⟩ := Submodule.Quotient.mk_surjective _ (a-b)
  have he : (Submodule.Quotient.mk (y • u) : QuotSMulTop x P) = 0 := by
    rw [Submodule.Quotient.mk_smul,hu,smul_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨v,hv⟩ := (quotient_zero _).mp he
  obtain ⟨t,ht,-⟩ := mid u v hv
  exact sub_eq_zero.mp (hu ▸ (show (Submodule.Quotient.mk u : QuotSMulTop x P) = 0 from
    (quotient_zero _).mpr ⟨t,ht.symm⟩))

theorem middle_pi (I : Type) (h : Middle R x y) : Middle (I → R) x y := by
  intro u v e
  choose t ht hv using fun i => h (u i) (v i) (congrFun e i)
  exact ⟨t,funext ht,funext hv⟩

theorem middle_free (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Free R P] (h : Middle R x y) : Middle P x y := by
  intro u v e
  let b := (Module.Free.chooseBasis R P).equivFun
  obtain ⟨t,ht,hv⟩ := middle_pi _ h (b u) (b v) (by rw [← map_smul,← map_smul,e])
  refine ⟨b.symm t,b.injective ?_,b.injective ?_⟩ <;> rw [map_smul,b.apply_symm_apply]
  · exact ht
  · exact hv

theorem coord_regular {σ B : Type} [CommRing B] {i j : σ} (h : i ≠ j) (m n : ℕ) :
    IsWeaklyRegular (MvPowerSeries σ B) [(MvPowerSeries.X i : MvPowerSeries σ B) ^ m,MvPowerSeries.X j ^ n] := by
  classical
  have hreg := PlaneAlgebra.regular_power B σ i m
  refine regular_iff.mpr ⟨hreg,?_⟩
  intro u v hv
  have hdiv : MvPowerSeries.X i ^ m ∣ (MvPowerSeries.X j ^ n) * u := ⟨v,hv.symm⟩
  have hu : MvPowerSeries.X i ^ m ∣ u := by
    rw [MvPowerSeries.X_pow_dvd_iff] at hdiv ⊢
    intro a ha
    have hb := hdiv (Finsupp.single j n + a) (by simp [h,ha])
    rwa [MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_add_monomial_mul,one_mul] at hb
  obtain ⟨t,rfl⟩ := hu
  exact ⟨t,rfl,hreg (hv.trans (mul_left_comm _ _ _))⟩

theorem both_regular {B : Type} [CommRing B] [IsNoetherianRing B] {i j : Bool}
    (h : i ≠ j) (m n : ℕ) :
    IsWeaklyRegular (PlaneAlgebra.Both Bool B)
      [(PlaneAlgebra.first B Bool (MvPowerSeries.X i)) ^ m,
       (PlaneAlgebra.first B Bool (MvPowerSeries.X j)) ^ n] := by
  let := PlaneAlgebra.flat_both B Bool
  have ht := (coord_regular (B := B) h m n).of_flat (S := PlaneAlgebra.Both Bool B)
  simp only [List.map_cons,List.map_nil,map_pow] at ht
  exact ht

end Support

namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra Support
variable {B : Type} [CommRing B]
local notation "S" => MvPowerSeries Bool B
local notation "E" => Both Bool B
local notation "X₁" => (X false : S)
local notation "X₂" => (X true : S)
local notation "l" => first B Bool
local notation "r" => second B Bool

def box (m n : ℕ) : Ideal S := Ideal.span {X₁^m,X₂^n}

theorem box_iff (m n : ℕ) (φ : S) :
    φ ∈ box m n ↔ ∀ a : Bool →₀ ℕ, a false < m → a true < n → coeff a φ = 0 := by
  rw [box,Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,rfl⟩ a ha hb
    rw [map_add]
    have h₁ : X₁^m ∣ u * X₁^m := dvd_mul_left _ _
    have h₂ : X₂^n ∣ v * X₂^n := dvd_mul_left _ _
    rw [X_pow_dvd_iff.mp h₁ a ha,X_pow_dvd_iff.mp h₂ a hb,zero_add]
  intro h
  let u : S := fun a => if a false < m then 0 else coeff a φ
  have hu (a) : coeff a u = if a false < m then 0 else coeff a φ := rfl
  have h₁ : X₁^m ∣ u := by
    refine X_pow_dvd_iff.mpr fun a ha => ?_
    simp [hu,ha]
  have h₂ : X₂^n ∣ φ-u := by
    refine X_pow_dvd_iff.mpr fun a ha => ?_
    rw [map_sub]
    by_cases e : a false < m
    · rw [h a e ha]
      simp [hu,e]
    simp [hu,e]
  obtain ⟨v,hv⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  exact ⟨v,w,by rw [mul_comm v,mul_comm w,← hv,← hw,add_sub_cancel]⟩

theorem approximate (m n : ℕ) (φ : S) :
    ∃ P : MvPolynomial Bool B, φ - (P : S) ∈ box m n := by
  let b := Finsupp.single false m + Finsupp.single true n
  refine ⟨trunc' B b φ,(box_iff _ _ _).mpr ?_⟩
  intro a ha hb
  have he : a ≤ b := by
    intro i
    cases i
    · simpa [b] using ha.le
    · simpa [b] using hb.le
  rw [map_sub,MvPolynomial.coeff_coe,coeff_trunc',ite_eq_left he,sub_self]

def mu : E →+* S := (Algebra.TensorProduct.lmul' (MvPolynomial Bool B)).toRingHom

theorem mu_left (f : S) : mu (l f) = f := by
  change Algebra.TensorProduct.lmul' (MvPolynomial Bool B)
    (TensorProduct.tmul _ f (1:S)) = f
  rw [Algebra.TensorProduct.lmul'_apply_tmul,mul_one]

theorem mu_right (f : S) : mu (r f) = f := by
  change Algebra.TensorProduct.lmul' (MvPolynomial Bool B)
    (TensorProduct.tmul _ (1:S) f) = f
  rw [Algebra.TensorProduct.lmul'_apply_tmul,one_mul]

def boxE (m n : ℕ) : Ideal E := Ideal.span {l X₁ ^ m,l X₂ ^ n}

theorem lift_box {φ : S} {m n : ℕ} (h : φ ∈ box m n) :
    l φ ∈ boxE m n ∧ r φ ∈ boxE m n := by
  rw [box,Ideal.mem_span_pair] at h
  obtain ⟨a,b,rfl⟩ := h
  simp only [map_add,map_mul,map_pow,← on_variable,boxE,Ideal.mem_span_pair]
  exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩

theorem difference (m n : ℕ) (φ : S) : r φ - l φ ∈ boxE m n := by
  obtain ⟨P,h⟩ := approximate m n φ
  have ht := Submodule.sub_mem (boxE (B := B) m n) (lift_box h).2 (lift_box h).1
  rwa [map_sub,map_sub,on_polynomial,sub_sub_sub_cancel_right] at ht

theorem diagonal (m n : ℕ) (u : E) : u - l (mu u) ∈ boxE m n := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add,map_add,add_sub_add_comm]
    exact (boxE m n).add_mem hu hv
  | tmul a b =>
    have h : TensorProduct.tmul (MvPolynomial Bool B) a b = l a * r b := by
      change _ = TensorProduct.tmul (MvPolynomial Bool B) a (1:S) *
        TensorProduct.tmul (MvPolynomial Bool B) (1:S) b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [h,map_mul,mu_left,mu_right,map_mul,← mul_sub]
    exact Ideal.mul_mem_left _ _ (difference _ _ _)

theorem contraction (m n : ℕ) (u : E) :
    u ∈ boxE m n ↔ mu u ∈ box m n := by
  constructor
  · intro h
    rw [boxE,Ideal.mem_span_pair] at h
    obtain ⟨a,b,rfl⟩ := h
    simp only [map_add,map_mul,map_pow,mu_left,box,Ideal.mem_span_pair]
    exact ⟨_,_,rfl⟩
  intro h
  simpa using (boxE m n).add_mem (diagonal m n u) (lift_box h).1

def diagonalEquiv (m n : ℕ) : (E ⧸ boxE (B:=B) m n) ≃+* (S ⧸ box (B:=B) m n) := by
  let q : (E ⧸ boxE (B:=B) m n) →+* (S ⧸ box (B:=B) m n) :=
    Ideal.quotientMap (box (B:=B) m n) (mu (B:=B)) (fun z hz => (contraction m n z).mp hz)
  apply RingEquiv.ofBijective q
  constructor
  · apply (injective_iff_map_eq_zero q).mpr
    intro z h
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((contraction m n t).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
  intro z
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk _ (l t),?_⟩
  change Ideal.Quotient.mk (box (B:=B) m n) (mu (l t)) = _
  rw [mu_left]

theorem diagonalEquiv_mk (m n : ℕ) (z : E) :
    diagonalEquiv (B:=B) m n (Ideal.Quotient.mk (boxE (B:=B) m n) z) = Ideal.Quotient.mk (box (B:=B) m n) (mu z) := rfl

end PlaneDiagonal
end
