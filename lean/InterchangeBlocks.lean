module

public import ThickDiagonal
public import KoszulLow
public import Mathlib.Tactic.LinearCombination

/-!
Interchanging two regular blocks. Middle exactness and the joint
annihilator test on every thickening follow by lifting two syzygies.
No interchange rule for regular sequences in a nonlocal ring is assumed.
-/

@[expose] public section

noncomputable section
namespace Support
open RingTheory.Sequence Module

variable {R S : Type} [CommRing R] [CommRing S] {x y a b : R}

/-- Two coordinate relations and two support parameters. The coordinate
relations are imposed first; the next results justify taking support first. -/
structure Blocks (x y a b : R) (q : R →+* S) : Prop where
  onto : Function.Surjective q
  zero : q x = 0 ∧ q y = 0
  gap : ∀ t, q t = 0 → t ∈ multiples R x y
  first : IsWeaklyRegular R [x,y]
  second : IsWeaklyRegular R [a,b]
  after : IsWeaklyRegular S [q a,q b]

/-- Middle exactness and trivial joint annihilator on the support quotient. -/
structure OnSupport (M : Type) [AddCommGroup M] [Module R M] (x y a b : R) : Prop where
  syzygy : ∀ u v : M, x • v - y • u ∈ multiples M a b →
    ∃ t, u - x • t ∈ multiples M a b ∧ v - y • t ∈ multiples M a b
  cancel : ∀ w : M, x • w ∈ multiples M a b → y • w ∈ multiples M a b → w ∈ multiples M a b

namespace Blocks
variable {q : R →+* S} (H : Blocks x y a b q)
include H

theorem middle_mod (u v : R) (h : x • v - y • u ∈ multiples R a b) :
    ∃ t, u - x • t ∈ multiples R a b ∧ v - y • t ∈ multiples R a b := by
  obtain ⟨l,r,hr⟩ := h
  simp only [smul_eq_mul] at hr
  have he := congrArg q hr
  rw [map_sub,map_mul,map_mul,map_add,map_mul q,map_mul q,H.zero.1,H.zero.2,
    zero_mul,zero_mul,sub_zero] at he
  obtain ⟨t,ht,ht'⟩ := (regular_iff.mp H.after).2 (q r) (-q l)
    (by simp only [smul_eq_mul]; linear_combination he)
  obtain ⟨t,rfl⟩ := H.onto t
  obtain ⟨c,d,hc⟩ := H.gap (l + b*t)
    (by rw [map_add,map_mul,← smul_eq_mul,← ht',add_neg_cancel])
  obtain ⟨e,f,he⟩ := H.gap (r - a*t)
    (by rw [map_sub,map_mul,← smul_eq_mul,← ht,sub_self])
  simp only [smul_eq_mul] at hc he
  obtain ⟨w,hw,hw'⟩ := (regular_iff.mp H.first).2 (u + a*d + b*f) (v - a*c - b*e) (by
    simp only [smul_eq_mul]; linear_combination hr + a*hc + b*he)
  exact ⟨w,⟨-d,-f,by rw [← hw]; simp only [smul_eq_mul]; ring⟩,
    ⟨c,e,by rw [← hw']; simp only [smul_eq_mul]; ring⟩⟩

theorem cancel_mod (w : R) (h : x • w ∈ multiples R a b) (h' : y • w ∈ multiples R a b) :
    w ∈ multiples R a b := by
  obtain ⟨l,m,hl⟩ := h
  obtain ⟨u,v,hu⟩ := h'
  simp only [smul_eq_mul] at hl hu
  obtain ⟨t,ht,ht'⟩ := (regular_iff.mp H.second).2 (y*m-x*v) (x*u-y*l) (by
    simp only [smul_eq_mul]; linear_combination y*hl - x*hu)
  simp only [smul_eq_mul] at ht ht'
  have hz : q t = 0 := by
    have he := congrArg q ht
    rw [map_sub,map_mul,map_mul,map_mul,H.zero.1,H.zero.2,zero_mul,zero_mul,sub_zero] at he
    exact (regular_iff.mp H.after).1 (he.symm.trans (mul_zero _).symm)
  obtain ⟨c,d,hd⟩ := H.gap t hz
  simp only [smul_eq_mul] at hd
  obtain ⟨hi,hm⟩ := regular_iff.mp H.first
  obtain ⟨s,hs,_⟩ := hm (l+b*d) (u-b*c) (by
    simp only [smul_eq_mul]; linear_combination ht' + b*hd)
  obtain ⟨r,hr,_⟩ := hm (m-a*d) (v+a*c) (by
    simp only [smul_eq_mul]; linear_combination -ht - a*hd)
  refine ⟨s,r,hi ?_⟩
  simp only [smul_eq_mul] at hs hr ⊢
  linear_combination hl + a*hs + b*hr

theorem on_support : OnSupport R x y a b := ⟨H.middle_mod,H.cancel_mod⟩

end Blocks

variable {M I : Type} [AddCommGroup M] [Module R M]

theorem coordinate [Fintype I] (e : Basis I R M) (w : M) :
    w ∈ multiples M a b ↔ ∀ i, e.repr w i ∈ multiples R a b := by
  constructor
  · rintro ⟨u,v,rfl⟩ i
    rw [map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
    exact ⟨_,_,rfl⟩
  intro h
  rw [← e.sum_repr w]
  exact Submodule.sum_mem _ (fun i _ => from_coeff (h i) (e i))

theorem OnSupport.free (H : OnSupport R x y a b)
    (M : Type) [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M] :
    OnSupport M x y a b := by
  let e := Free.chooseBasis R M
  constructor
  · intro u v h
    rw [coordinate e] at h
    simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply] at h
    choose t ht using fun i => H.syzygy _ _ (h i)
    refine ⟨∑ i, t i • e i,?_⟩
    simp only [coordinate e,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,
      e.repr_sum_self t]
    exact ⟨fun i => (ht i).1,fun i => (ht i).2⟩
  intro w h g
  rw [coordinate e] at h g ⊢
  simp only [map_smul,Finsupp.smul_apply] at h g
  exact fun i => H.cancel _ (h i) (g i)

end Support
end
