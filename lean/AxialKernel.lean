module

public import WedgePrefix

/-!
The kernel of deleting two coordinates on each exterior power.
Wedging twice with the two coordinates annihilates this kernel, also
modulo any two support parameters.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Support
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]

structure Split (π : Q →ₗ[R] P) (ι : P →ₗ[R] Q) (e f : Q) : Prop where
  left : π.comp ι = LinearMap.id
  first : π e = 0
  second : π f = 0
  write : ∀ z : Q, ∃ a b : R, z = ι (π z) + a • e + b • f

namespace Split
variable {π : Q →ₗ[R] P} {ι : P →ₗ[R] Q} {e f : Q} (s : Split π ι e f)
local notation "Λ" n:max => (⋀[R]^n Q)
local notation "p" n:max => exteriorPower.map n π
local notation "j" n:max => exteriorPower.map n ι

include s

theorem ext_left (n : ℕ) (w : ⋀[R]^n P) : (p n) ((j n) w) = w := by
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,s.left,
    exteriorPower.map_id,LinearMap.id_apply]

omit s in
theorem ext_zero (w : Λ 0) : (j 0) ((p 0) w) = w := by
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,zero_map]

def axial (e f : Q) (n : ℕ) : Submodule R (Λ (n+1)) :=
  (prepend n e).range ⊔ (prepend n f).range

omit s in
theorem axial_iff (n : ℕ) (w : Λ (n+1)) :
    w ∈ axial e f n ↔ ∃ u v, w = prepend n e u + prepend n f v := by
  rw [axial,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,_,rfl⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩

omit s in
theorem pre_axial (n : ℕ) (z : Q) {w : Λ (n+1)} (h : w ∈ axial e f n) :
    prepend (n+1) z w ∈ axial e f (n+1) := by
  obtain ⟨u,v,rfl⟩ := (axial_iff _ _).mp h
  exact (axial_iff _ _).mpr ⟨-prepend n z u,-prepend n z v,by
    rw [map_add,pre_swap n z e,pre_swap n z f,map_neg,map_neg]⟩

theorem projected_of (n : ℕ) (w : Λ (n+1))
    (aux : ∀ (z : Q) (t : Λ n), prepend n z (t - (j n) ((p n) t)) ∈ axial e f n) :
    w - (j (n+1)) ((p (n+1)) w) ∈ axial e f n := by
    induction w using pre_generators with
    | pre z t =>
      obtain ⟨a,b,h⟩ := s.write z
      rw [pre_map,pre_map]
      have hh : prepend n z ((j n) ((p n) t)) -
          prepend n (ι (π z)) ((j n) ((p n) t)) ∈ axial e f n := by
        refine (axial_iff _ _).mpr ⟨a • (j n) ((p n) t),b • (j n) ((p n) t),?_⟩
        conv => lhs; lhs; rw [h,pre_add,pre_add,pre_smul,pre_smul]
        rw [map_smul,map_smul]
        abel
      have g := (axial e f n).add_mem (aux z t) hh
      rwa [map_sub,sub_add_sub_cancel] at g
    | zero => simp
    | add u t hu ht =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Submodule.add_mem _ hu ht
    | smul r u hu =>
      rw [map_smul,map_smul]
      simpa only [smul_sub] using (axial e f n).smul_mem r hu

theorem projected (n : ℕ) (w : Λ (n+1)) :
    w - (j (n+1)) ((p (n+1)) w) ∈ axial e f n := by
  induction n with
  | zero =>
    apply s.projected_of
    intro z t
    rw [ext_zero,sub_self,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    apply s.projected_of
    intro z t
    exact pre_axial n z (ih t)

theorem kernel (n : ℕ) {w : Λ (n+1)} (h : (p (n+1)) w = 0) :
    ∃ u v, w = prepend n e u + prepend n f v := by
  have hz := s.projected n w
  rw [h,map_zero,sub_zero] at hz
  exact (axial_iff _ _).mp hz

theorem double (n : ℕ) {w : Λ n} (h : (p n) w = 0) :
    prepend (n+1) e (prepend n f w) = 0 := by
  cases n with
  | zero =>
    have hh := ext_zero (π:=π) (ι:=ι) w
    rw [h,map_zero] at hh
    rw [← hh,map_zero,map_zero]
  | succ n =>
    obtain ⟨u,v,rfl⟩ := s.kernel n h
    rw [map_add,pre_self,add_zero,pre_swap n f e,map_neg,pre_self,neg_zero]

theorem double_mod (n : ℕ) {a b : R} {w : Λ n}
    (h : (p n) w ∈ multiples (⋀[R]^n P) a b) :
    prepend (n+1) e (prepend n f w) ∈ multiples (Λ (n+2)) a b := by
  have ht := s.double n (w:=w - (j n) ((p n) w)) (by rw [map_sub,s.ext_left,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at ht
  rw [ht]
  exact send_multiple _ (send_multiple _ (send_multiple _ h))

theorem swap : Split π ι f e := by
  refine ⟨s.left,s.second,s.first,fun z => ?_⟩
  obtain ⟨a,b,h⟩ := s.write z
  exact ⟨b,a,h.trans (add_right_comm _ _ _)⟩

theorem contract_axis (d : Q →ₗ[R] R) (n : ℕ) (w : Λ n) :
    (p n) (boundary d n (prepend n e w)) = d e • (p n) w := by
  cases n with
  | zero => rw [initial_rule,map_smul]
  | succ k => rw [prefix_rule,map_sub,map_smul,pre_map,s.first,pre_zero,sub_zero]

end Split
end KoszulExterior
end
