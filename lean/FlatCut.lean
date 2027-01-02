module

public import PolynomialRegular
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
Cutting a flat chart by an equation and lifting weak regularity from
the reduced equation to any power. The argument does not permute a
regular sequence over the non-Noetherian tensor.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular

open RingTheory.Sequence
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem flat_quot (f : R →+* S) (hf : f.Flat) {I : Ideal R} {J : Ideal S}
    (h : J = I.map f) :
    ∃ g : R ⧸ I →+* S ⧸ J, g.Flat ∧
      ∀ x, g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (f x) := by
  subst J
  let : Algebra R S := f.toAlgebra
  have h' : Module.Flat R S := hf
  refine ⟨algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S)),?_,fun _ => rfl⟩
  change (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv

theorem cut (k : Type) [CommRing k] [Algebra k T] [Algebra k S] (a : S)
    (f : T ⊗[k] S →+* R) (hf : f.Flat) :
    ∃ g : T ⊗[k] (S ⧸ Ideal.span {a}) →+* R ⧸ Ideal.span {f ((1:T) ⊗ₜ[k] a)},
      g.Flat ∧ ∀ t s, g (t ⊗ₜ[k] (Ideal.Quotient.mk _ s)) =
        Ideal.Quotient.mk _ (f (t ⊗ₜ[k] s)) := by
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R:=k) T S T (Ideal.span {a})
  let J : Ideal (T ⊗[k] S) := Ideal.map Algebra.TensorProduct.includeRight (Ideal.span {a})
  have he : Ideal.span {f ((1:T) ⊗ₜ[k] a)} = J.map f := by
    simp only [J,Ideal.map_span,Set.image_singleton]
    rfl
  obtain ⟨q,hq,hw⟩ := flat_quot f hf he
  exact ⟨q.comp e.toRingHom,(RingHom.Flat.of_bijective e.bijective).comp hq,
    fun t s => by
      change q (e _) = _
      rw [show e (t ⊗ₜ[k] (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk J (t ⊗ₜ[k] s) from
        Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul _ _ _ _ _ _,hw]⟩

def Cancels (I : Ideal R) (x : R) : Prop := ∀ t, x*t ∈ I → t ∈ I

theorem modulo (I : Ideal R) (x t : R) :
    t ∈ Ideal.span {x} ⊔ I ↔ ∃ b, t - x*b ∈ I := by
  constructor
  · intro ht
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hu
    exact ⟨b,by simpa using hz⟩
  rintro ⟨b,hb⟩
  exact Submodule.mem_sup.mpr ⟨x*b,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    _,hb,by ring⟩

theorem commute_cancel {x y : R} {I : Ideal R} (hx : Cancels I x)
    (hy : Cancels (Ideal.span {x} ⊔ I) y) : Cancels (Ideal.span {y} ⊔ I) x := by
  intro t ht
  obtain ⟨a,ha⟩ := (modulo _ _ _).mp ht
  obtain ⟨b,hb⟩ := (modulo _ _ _).mp
    (hy a ((modulo _ _ _).mpr ⟨t,by simpa using I.neg_mem ha⟩))
  apply (modulo _ _ _).mpr
  refine ⟨b,hx _ ?_⟩
  convert I.add_mem ha (I.mul_mem_left y hb) using 1
  ring

theorem power_cancel {x y : R} {I : Ideal R} (hx : Cancels I x)
    (hy : Cancels (Ideal.span {x} ⊔ I) y) (n : ℕ) :
    Cancels (Ideal.span {x^n} ⊔ I) y := by
  induction n with
  | zero =>
    intro t _
    rw [pow_zero,Ideal.span_singleton_one,top_sup_eq]
    exact Submodule.mem_top
  | succ n ih =>
    intro t ht
    obtain ⟨a,ha⟩ := (modulo _ _ _).mp ht
    rw [pow_succ',mul_assoc] at ha
    obtain ⟨b,hb⟩ := (modulo _ _ _).mp (hy t ((modulo _ _ _).mpr ⟨_,ha⟩))
    have h' := hx (y*b - x^n*a) (by
      convert I.sub_mem ha (I.mul_mem_left y hb) using 1
      ring)
    obtain ⟨c,hc⟩ := (modulo _ _ _).mp (ih b ((modulo _ _ _).mpr ⟨_,h'⟩))
    refine (modulo _ _ _).mpr ⟨c,?_⟩
    convert I.add_mem hb (I.mul_mem_left x hc) using 1
    ring

theorem thicken {w : R} {l : List R} (h : IsWeaklyRegular R (w :: l)) (n : ℕ) :
    IsWeaklyRegular R (w^n :: l) ∧ Cancels (Ideal.ofList l) w := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [isWeaklyRegular_singleton_iff] at h
    refine ⟨(isWeaklyRegular_singleton_iff _ _).mpr (h.pow _),?_⟩
    rw [Ideal.ofList_nil]
    intro a ha
    exact h ((show w*a = 0 from ha).trans (mul_zero w).symm)
  | append_singleton l a ih =>
    rw [← List.cons_append,cancel_iff,Ideal.ofList_cons] at h
    obtain ⟨h₁,h₂⟩ := ih h.1
    rw [← List.cons_append,cancel_iff,Ideal.ofList_cons,Ideal.ofList_append,
      Ideal.ofList_singleton,sup_comm (Ideal.ofList l)]
    exact ⟨⟨h₁,power_cancel h₂ h.2 n⟩,commute_cancel h₂ h.2⟩

theorem reduce_iff {w : R} {l : List R} :
    IsWeaklyRegular R (w :: l) ↔ IsSMulRegular R w ∧
    IsWeaklyRegular (R ⧸ Ideal.span {w}) (l.map (Ideal.Quotient.mk (Ideal.span {w}))) := by
  rw [isWeaklyRegular_cons_iff]
  apply and_congr_right'
  have he := Submodule.ideal_span_singleton_smul w (⊤ : Submodule R R)
  rw [Ideal.smul_eq_mul,Ideal.mul_top] at he
  refine ((Submodule.quotEquivOfEq _ _ he.symm).isWeaklyRegular_congr l).trans ?_
  exact (isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {w}) _ _).symm

theorem thick_quotient {w : R} {l : List R} (hw : IsSMulRegular R w)
    (h : IsWeaklyRegular (R ⧸ Ideal.span {w}) (l.map (Ideal.Quotient.mk (Ideal.span {w}))))
    (n : ℕ) : IsWeaklyRegular (R ⧸ Ideal.span {w^n})
      (l.map (Ideal.Quotient.mk (Ideal.span {w^n}))) :=
  (reduce_iff.mp (thicken (reduce_iff.mpr ⟨hw,h⟩) n).1).2

end DiagonalRegular
end
