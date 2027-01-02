module

public import FlatCut

/-!
Three operations on weak regularity used on a neighborhood of a line.
Reordering uses cancellation modulo every prefix. A divisor of the first
entry may replace it. Flat charts descend through a specified quotient.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence
variable {R S U I : Type} [CommRing R] [CommRing S] [CommRing U]

/-- Move the last member to the front when it cancels modulo every
prefix. Regular lists need not be freely permuted in the rings here. -/
theorem move_first (a : R) (v : I → R)
    (h : ∀ l : List I, l.Nodup → IsWeaklyRegular R (l.map v ++ [a]))
    {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular R (a :: l.map v) := by
  induction l using List.reverseRecOn with
  | nil => exact h [] hl
  | append_singleton l i ih =>
    have hc := h _ hl
    rw [List.map_append,List.map_singleton,cancel_iff,Ideal.ofList_append,
      Ideal.ofList_singleton,cancel_iff,sup_comm (Ideal.ofList _)] at hc
    rw [List.map_append,List.map_singleton,← List.cons_append,cancel_iff,Ideal.ofList_cons]
    exact ⟨ih (List.nodup_append.mp hl).1,commute_cancel hc.1.2 hc.2⟩

theorem factor_cancel {x y z : R} {J : Ideal R}
    (hc : Cancels J (x*y)) (hz : Cancels (Ideal.span {x*y} ⊔ J) z) :
    Cancels (Ideal.span {x} ⊔ J) z := by
  intro t ht
  obtain ⟨r,hr⟩ := (modulo _ _ _).mp ht
  have h : z * (y*t) ∈ Ideal.span {x*y} ⊔ J := by
    refine (modulo _ _ _).mpr ⟨r,?_⟩
    convert J.mul_mem_left y hr using 1
    ring
  obtain ⟨s,hs⟩ := (modulo _ _ _).mp (hz _ h)
  refine (modulo _ _ _).mpr ⟨s,hc _ ?_⟩
  convert J.mul_mem_left x hs using 1
  ring

theorem factor_first {x y : R} {l : List R} (h : IsWeaklyRegular R (y::l)) (hf : x ∣ y) :
    IsWeaklyRegular R (x::l) := by
  obtain ⟨z,rfl⟩ := hf
  induction l using List.reverseRecOn with
  | nil =>
    rw [isWeaklyRegular_singleton_iff] at h ⊢
    rw [mul_comm] at h
    exact h.of_mul
  | append_singleton l i ih =>
    rw [← List.cons_append,cancel_iff,Ideal.ofList_cons] at h ⊢
    exact ⟨ih h.1,factor_cancel (thicken h.1 1).2 h.2⟩

theorem regular_suffix {s l : List R} (h : IsWeaklyRegular R (s++l)) :
    IsWeaklyRegular (R ⧸ Ideal.ofList s) (l.map (Ideal.Quotient.mk (Ideal.ofList s))) := by
  have ht := ((isWeaklyRegular_append_iff _ _ _).mp h).2
  have he : Ideal.ofList s • (⊤ : Submodule R R) = Ideal.ofList s :=
    (Ideal.smul_eq_mul _ ⊤).trans (Ideal.mul_top _)
  rw [he] at ht
  exact (isWeaklyRegular_map_algebraMap_iff _ _ _).mpr ht

theorem reduce_flat (r : R →+* S) (hr : Function.Surjective r)
    (x : R) (hk : RingHom.ker r = Ideal.span {x}) (g : R →+* U) (hg : g.Flat) :
    ∃ q : S →+* U ⧸ Ideal.span {g x}, q.Flat ∧
      ∀ t, q (r t) = Ideal.Quotient.mk _ (g t) := by
  obtain ⟨f,hf,he⟩ := flat_quot g hg (I:=RingHom.ker r) (J:=Ideal.span {g x}) (by
    rw [hk,Ideal.map_span,Set.image_singleton])
  let a := RingHom.quotientKerEquivOfSurjective hr
  refine ⟨f.comp a.symm.toRingHom,(RingHom.Flat.of_bijective a.symm.bijective).comp hf,?_⟩
  intro t
  change f (a.symm (r t)) = _
  rw [show a.symm (r t) = Ideal.Quotient.mk _ t from a.symm_apply_eq.mpr
    (RingHom.quotientKerEquivOfSurjective_apply_mk hr t).symm,he]

end DiagonalRegular
end
