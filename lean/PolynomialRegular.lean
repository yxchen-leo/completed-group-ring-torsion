module

public import RegularBlocks
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.RingHom.Flat

/-!
Regularity of the polynomial diagonal by partial evaluation. The
coordinate differences can be multiplied by units. A nonzero constant
from a domain is still regular after the coordinate block.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence MvPolynomial

variable {T R S I : Type} [CommRing T] [CommRing R] [CommRing S]

theorem cancel_iff (L : List R) (a : R) :
    IsWeaklyRegular R (L ++ [a]) ↔ IsWeaklyRegular R L ∧
      ∀ t, a*t ∈ Ideal.ofList L → t ∈ Ideal.ofList L := by
  rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff]
  refine and_congr_right' ⟨PlaneKoszul.cancel_regular,fun h => ?_⟩
  have hi : Ideal.ofList L • (⊤ : Submodule R R) = Ideal.ofList L :=
    (Ideal.smul_eq_mul _ ⊤).trans (Ideal.mul_top _)
  rw [hi]
  intro u v he
  obtain ⟨x,rfl⟩ := (Ideal.ofList L).mkQ_surjective u
  obtain ⟨y,rfl⟩ := (Ideal.ofList L).mkQ_surjective v
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply h
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (Ideal.ofList L).mkQ (a*(x-y)) = 0
  rw [← smul_eq_mul,map_smul,map_sub,smul_sub,sub_eq_zero]
  exact he

theorem of_factors {l : List I} {a b : I → R} (hb : IsWeaklyRegular R (l.map b))
    (h : ∀ i ∈ l, ∃ u : R, IsUnit u ∧ a i = u*b i) :
    IsWeaklyRegular R (l.map a) ∧ Ideal.ofList (l.map a) = Ideal.ofList (l.map b) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨hb,rfl⟩
  | append_singleton l i ih =>
    rw [List.map_append,List.map_singleton,cancel_iff] at hb
    obtain ⟨h₁,h₂⟩ := ih hb.1 (fun j hj => h j (List.mem_append_left _ hj))
    obtain ⟨u,hu,he⟩ := h i (by simp)
    rw [List.map_append,List.map_singleton,List.map_append,List.map_singleton,cancel_iff,h₂,he]
    refine ⟨⟨h₁,fun t ht => hb.2 t ?_⟩,?_⟩
    · rw [mul_assoc] at ht
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp ht
    have hi (l : List R) (x : R) :
        Ideal.ofList (l ++ [x]) = Ideal.ofList l ⊔ Ideal.span {x} := by
      rw [Ideal.ofList,Ideal.ofList,← Ideal.span_union]
      congr 1
      ext a
      simp [or_comm]
    rw [hi,hi,h₂,Ideal.span_singleton_mul_left_unit hu]

variable (a : I → T)
local notation "A" => MvPolynomial I T

def delta (i : I) : A := X i - C (a i)

def specialize [DecidableEq I] (l : List I) : A →ₐ[T] A :=
  aeval (fun i => if i ∈ l then C (a i) else X i)

theorem equations [DecidableEq I] (l : List I) :
    RingHom.ker (specialize a l).toRingHom = Ideal.ofList (l.map (delta a)) := by
  let D := Ideal.ofList (l.map (delta a))
  let q := Ideal.Quotient.mk D
  apply le_antisymm
  · have h : q.comp (specialize a l).toRingHom = q := by
      apply MvPolynomial.ringHom_ext
      · intro t
        rw [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          specialize,aeval_C]
        rfl
      intro i
      rw [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,specialize,aeval_X]
      split
      · rename_i hi
        symm
        apply Ideal.Quotient.eq.mpr
        exact Ideal.subset_span (List.mem_map.mpr ⟨i,hi,rfl⟩)
      rfl
    intro t ht
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q t = 0
    rw [← h,RingHom.comp_apply,RingHom.mem_ker.mp ht,map_zero]
  apply Ideal.span_le.mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  rw [SetLike.mem_coe,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    delta,map_sub,specialize,aeval_X,ite_eq_left hi,aeval_C]
  exact sub_self _

variable [IsDomain T]

theorem delta_ne (i : I) : delta a i ≠ 0 := by
  intro h
  have he := congrArg (eval fun _ : I => a i + 1) h
  simp [delta] at he

theorem regular_deltas {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular A (l.map (delta a)) := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact IsWeaklyRegular.nil _ _
  | append_singleton s i ih =>
    rw [List.map_append,List.map_singleton,cancel_iff]
    refine ⟨ih (List.nodup_append.mp hl).1,?_⟩
    have hi : i ∉ s := fun h => (List.nodup_append.mp hl).2.2 i h i (by simp) rfl
    intro t ht
    have he : specialize a s (delta a i) = delta a i := by
      rw [delta,map_sub,specialize,aeval_X,ite_eq_right hi,aeval_C]
      rfl
    rw [← equations,RingHom.mem_ker] at ht ⊢
    change specialize a s (delta a i*t) = 0 at ht
    rw [map_mul,he] at ht
    exact (mul_eq_zero.mp ht).resolve_left (delta_ne a i)

theorem regular_extra {l : List I} (hl : l.Nodup) {t : T} (ht : t ≠ 0) :
    IsWeaklyRegular A (l.map (delta a) ++ [C t]) := by
  classical
  rw [cancel_iff]
  refine ⟨regular_deltas a hl,?_⟩
  intro u hu
  rw [← equations,RingHom.mem_ker] at hu ⊢
  change specialize a l (C t * u) = 0 at hu
  rw [map_mul,specialize,aeval_C] at hu
  refine (mul_eq_zero.mp hu).resolve_left ?_
  change (C t : A) ≠ 0
  simpa using ht

end DiagonalRegular
end
