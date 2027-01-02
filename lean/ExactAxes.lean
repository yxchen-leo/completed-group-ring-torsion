module

public import AxisElimination

/-!
Lifting with prescribed differential in the first two degrees.
This is stronger than lifting cycles: it gives a lift of all three
coordinates of an augmented cycle with prescribed constant term.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul Support Module
variable {R S P V : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
  [AddCommGroup V] [Module S V]
local notation "L" => ⋀[R]^2 P
local notation "W" => ⋀[S]^2 V

namespace ComplexMap
variable {f : R →+* S} {d : P →ₗ[R] R} {δ : V →ₗ[S] S} (π : ComplexMap f d δ)

structure Exact : Prop where
  onto : Function.Surjective f
  first : ∀ t u, δ u = f t → ∃ a, d a = t ∧ π.one.map a = u
  second : ∀ z w, d z = 0 → differential δ w = π.one.map z →
    ∃ a, differential d a = z ∧ π.two.map a = w

variable {e g : P}
theorem exact_of_pair (hf : Function.Surjective f) (h : Function.Surjective π.one.map)
    (he : π.one.map e = 0) (hg : π.one.map g = 0)
    (h₀ : ∀ t, f t = 0 → t ∈ multiples R (d e) (d g))
    (h₁ : ∀ u, π.one.map u = 0 → ∃ (a b : P) (r s : R),
      u = d e • a + d g • b + r • e + s • g)
    (hm : Middle R (d e) (d g)) : π.Exact := by
  refine ⟨hf,?_,?_⟩
  · intro t u hu
    obtain ⟨z,rfl⟩ := h u
    have hh := h₀ (d z-t) (by rw [map_sub,← π.chain,hu,sub_self])
    obtain ⟨r,s,hs⟩ := hh
    refine ⟨z - (r • e + s • g),?_,?_⟩
    · rw [map_sub,map_add,map_smul,map_smul,sub_eq_iff_eq_add.mp hs]
      simp only [smul_eq_mul]
      ring
    rw [map_sub,map_add,π.one.smul,π.one.smul,he,hg,smul_zero,smul_zero,add_zero,sub_zero]
  intro t w ht hw
  obtain ⟨z,rfl⟩ := π.onto hf h w
  obtain ⟨a,b,r,s,hz⟩ := h₁ (differential d z - t)
    (by rw [map_sub,← π.commute,hw,sub_self])
  have hu : d (differential d z - t) = 0 := by rw [map_sub,db,ht,sub_zero]
  rw [hz,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul] at hu
  have h' : d e • (r + d a) = d g • (-(s + d b)) := by
    rw [← sub_eq_zero]
    convert hu using 1
    simp only [smul_eq_mul]
    ring
  obtain ⟨c,hc',hc⟩ := hm _ _ h'
  refine ⟨z - wed R e a - wed R g b + c • wed R e g,?_,?_⟩
  · rw [map_add,map_sub,map_sub,map_smul,wedge,wedge,wedge,sub_eq_iff_eq_add.mp hz]
    have hr : r = d g • c - d a := eq_sub_of_add_eq hc
    have hs : s = -(d e • c) - d b := eq_sub_of_add_eq (neg_eq_iff_eq_neg.mp hc')
    rw [hr,hs]
    module
  rw [map_add,map_sub,map_sub,π.two.smul,π.wed_map,π.wed_map,π.wed_map,he,hg,
    wed_zero,wed_neg S (π.one.map a),wed_neg S (π.one.map b),wed_zero,wed_zero,
    neg_zero,sub_zero,sub_zero,smul_zero,add_zero]

end ComplexMap

namespace Axes
variable {I : Type} [Fintype I] {f : R →+* S} {a : Bool ⊕ I → R}
  (h : ∀ i : Bool, f (a (.inl i)) = 0)
  (hf : Function.Surjective f)
  (hk : ∀ t, f t = 0 → t ∈ multiples R (a (.inl false)) (a (.inl true)))
include hf hk h

theorem exact_drop (hm : Middle R (a (.inl false)) (a (.inl true))) :
    (drop f a h).Exact := by
  refine (drop f a h).exact_of_pair hf (forget_onto f hf)
    (forget_zero f false) (forget_zero f true) ?_ ?_ ?_
  · rwa [single_form,single_form]
  · rw [single_form,single_form]
    exact split_kernel hk
  rwa [single_form,single_form]
end Axes

namespace ComplexMap
variable {f : R →+* S} {d : P →ₗ[R] R} {δ : V →ₗ[S] S} {π : ComplexMap f d δ}

theorem send_cycle (π : ComplexMap f d δ) {x y t : R} {u v : P} {w : L}
    (h : (low d).Cycle x y t u v w) :
    (low δ).Cycle (f x) (f y) (f t) (π.one.map u) (π.one.map v) (π.two.map w) := by
  change d u = _ ∧ d v = _ ∧ differential d w = _ at h
  change δ _ = _ ∧ δ _ = _ ∧ differential δ _ = _
  rw [π.chain,π.chain,π.commute,h.1,h.2.1,h.2.2,map_sub,π.one.smul,π.one.smul]
  exact ⟨map_mul _ _ _,map_mul _ _ _,rfl⟩

namespace Exact
variable (H : π.Exact)
include H

theorem lift_cycle (x y t : R) {u v : V} {w : W}
    (h : (low δ).Cycle (f x) (f y) (f t) u v w) :
    ∃ a b c, (low d).Cycle x y t a b c ∧
      π.one.map a = u ∧ π.one.map b = v ∧ π.two.map c = w := by
  obtain ⟨a,ha,rfl⟩ := H.first (x*t) u (h.1.trans (map_mul _ _ _).symm)
  obtain ⟨b,hb,rfl⟩ := H.first (y*t) v (h.2.1.trans (map_mul _ _ _).symm)
  obtain ⟨c,hc,hc'⟩ := H.second (x • b - y • a) w
    (by rw [map_sub,map_smul,map_smul,ha,hb,smul_eq_mul,smul_eq_mul];ring)
    (by rw [map_sub,π.one.smul,π.one.smul];exact h.2.2)
  exact ⟨a,b,c,⟨ha,hb,hc⟩,rfl,rfl,hc'⟩

end Exact
end ComplexMap
end SeriesLocal
end
