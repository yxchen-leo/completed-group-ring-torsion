module

public import DropExterior

/-!
For a regular pair the full projection has acyclic kernel. The lifting
boundary is chosen in the kernel itself, which is essential for lifting
cycles with prescribed projection.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module Support RingTheory.Sequence

variable {R S I P : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]

theorem no_denominator {w : P} : w ∈ multiples P (0:R) 0 ↔ w = 0 := by
  constructor
  · rintro ⟨u,v,rfl⟩
    rw [zero_smul,zero_smul,zero_add]
  rintro rfl
  exact Submodule.zero_mem _

theorem ordinary_pair {x y : R} (h : IsWeaklyRegular R [x,y]) :
    OnSupport R x y 0 0 := by
  obtain ⟨hx,hm⟩ := regular_iff.mp h
  constructor
  · intro u v he
    rw [no_denominator,sub_eq_zero] at he
    obtain ⟨t,hu,hv⟩ := hm u v he
    exact ⟨t,no_denominator.mpr (sub_eq_zero.mpr hu),no_denominator.mpr (sub_eq_zero.mpr hv)⟩
  intro z hz _
  exact no_denominator.mpr (hx ((no_denominator.mp hz).trans (smul_zero _).symm))

namespace Split
variable [Fintype I] [Module.Free R P] [Module.Finite R P]
    {π : P →ₗ[R] (I → R)} {ι : (I → R) →ₗ[R] P} {e f : P}
    (s : Split π ι e f) (q : R →+* S) (d : P →ₗ[R] R)
local notation "Λ" n:max => (⋀[R]^n P)
local notation "pr" n:max => exteriorPower.map n π
local notation "j" n:max => exteriorPower.map n ι

omit [Fintype I] [Module.Free R P] [Module.Finite R P] in
include s in
theorem drop_onto (hq : Function.Surjective q) (n : ℕ) :
    Function.Surjective (drop q π n) := by
  intro w
  obtain ⟨u,rfl⟩ := send_onto q hq n w
  exact ⟨(j n) u,by rw [drop,LinearMap.comp_apply,s.ext_left]⟩

include s in
theorem drop_kernel (hr : IsWeaklyRegular R [d e,d f])
    (hq : ∀ t, q t = 0 → t ∈ multiples R (d e) (d f))
    (n : ℕ) (w : Λ n) (hw : lower d n w = 0) (hp : drop q π n w = 0) :
    ∃ z, drop q π (n+1) z = 0 ∧ boundary d n z = w := by
  obtain ⟨u,v,h⟩ := send_ker q hq n ((pr n) w) hp
  let t := prepend n e ((j n) u) + prepend n f ((j n) v)
  have ht : (pr (n+1)) t = 0 := by
    unfold t
    rw [map_add,pre_map,pre_map,s.first,s.second,pre_zero,pre_zero,zero_add]
  have hv : (pr n) (w - boundary d n t) = 0 := by
    unfold t
    rw [map_sub,map_add,map_add,s.contract_axis,s.swap.contract_axis,s.ext_left,s.ext_left,
      ← h,sub_self]
  obtain ⟨z,hz,h'⟩ := s.exact_projection d (ordinary_pair hr) n hv
    (by rw [no_denominator,map_sub,hw,lower_square,sub_zero])
  rw [no_denominator,sub_eq_zero] at h'
  exact ⟨t+z,by rw [drop,LinearMap.comp_apply,map_add,ht,hz,zero_add,map_zero],by
    rw [map_add,← h',add_sub_cancel]⟩

end Split
end KoszulExterior
end
