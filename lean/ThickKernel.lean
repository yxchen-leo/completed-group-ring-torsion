module

public import InterchangeBlocks
public import AxialKernel

/-!
Kernel of the exterior projection on a thickening. After removing
the mixed terms by a Koszul boundary with zero projection, the residual
class wedges to zero with either axial generator. The joint annihilator
calculation then removes the residual term.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Support
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]


namespace Split
variable {π : Q →ₗ[R] P} {ι : P →ₗ[R] Q} {e f : Q} (s : Split π ι e f)
local notation "Λ" n:max => (⋀[R]^n Q)
local notation "p" n:max => exteriorPower.map n π
local notation "j" n:max => exteriorPower.map n ι


variable (d : Q →ₗ[R] R) {a b : R}

theorem erase (n : ℕ) (u v : Q) (t : Λ n) :
    prepend (n+1) u (boundary d (n+1) (prepend (n+1) u (prepend n v t))) =
      d u • prepend (n+1) u (prepend n v t) := by
  rw [prefix_rule,map_sub,pre_self,sub_zero,map_smul]

theorem erase_other (n : ℕ) (u v : Q) (t : Λ n) :
    prepend (n+1) v (boundary d (n+1) (prepend (n+1) u (prepend n v t))) =
      d v • prepend (n+1) u (prepend n v t) := by
  rw [pre_swap n u v,map_neg,map_neg,erase,smul_neg]

theorem contracted_zero (n : ℕ) (u : Q) (w : Λ n)
    (hw : lower d n w ∈ multiples (prior R Q n) a b)
    (hu : prepend n u w ∈ multiples (Λ (n+1)) a b) :
    d u • w ∈ multiples (Λ n) a b := by
  exact (Submodule.sub_mem_iff_right _ (send_multiple (boundary d n) hu)).mp (pre_cycle d n u w hw)

variable [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]
    (reg : OnSupport R (d e) (d f) a b)
include s reg

theorem pure_kernel (n : ℕ) {w : Λ (n+1)} (hp : (p (n+1)) w = 0)
    (hw : boundary d n w ∈ multiples (Λ n) a b) :
    ∃ z, (p (n+2)) z = 0 ∧ w - boundary d (n+1) z ∈ multiples (Λ (n+1)) a b := by
  obtain ⟨u,v,rfl⟩ := s.kernel n hp
  have hh := send_multiple (p n) hw
  rw [map_add,map_add,s.contract_axis,s.swap.contract_axis] at hh
  obtain ⟨t,h₁,h₂⟩ := (reg.free (⋀[R]^n P)).syzygy ((p n) v) (-(p n) u)
    (by rw [smul_neg,show -(d e • (p n) u) - d f • (p n) v = -(d e • (p n) u+d f • (p n) v) by abel];exact (multiples _ _ _).neg_mem hh)
  let z := prepend (n+1) e (prepend n f ((j n) t))
  let c := prepend n e u + prepend n f v - boundary d (n+1) z
  have hc : boundary d n c ∈ multiples (Λ n) a b := by
    unfold c
    rwa [map_sub,square_zero,sub_zero]
  refine ⟨z,by unfold z; rw [pre_map,s.first,pre_zero],(reg.free (Λ (n+1))).cancel c
    (contracted_zero d _ _ _ hc ?_) (contracted_zero d _ _ _ hc ?_)⟩
  · have he := s.double_mod n (w:=v-d e • (j n) t) (a:=a) (b:=b)
      (by rw [map_sub,map_smul,s.ext_left];exact h₁)
    unfold c z
    rw [map_sub,map_add,pre_self,zero_add,erase]
    rwa [map_sub,map_smul,map_sub,map_smul] at he
  have he := s.swap.double_mod n (w:=u+d f • (j n) t) (a:=a) (b:=b) (by
    rw [map_add,map_smul,s.ext_left]
    have hneg := (multiples _ a b).neg_mem h₂
    rw [neg_sub,sub_neg_eq_add,add_comm] at hneg
    exact hneg)
  unfold c z
  rw [map_sub,map_add,pre_self,add_zero,erase_other,pre_swap n e f,smul_neg,sub_neg_eq_add]
  rwa [map_add,map_smul,map_add,map_smul] at he

theorem exact_projection (n : ℕ) {w : Λ n} (hp : (p n) w = 0)
    (hw : lower d n w ∈ multiples (prior R Q n) a b) :
    ∃ z, (p (n+1)) z = 0 ∧ w - boundary d n z ∈ multiples (Λ n) a b := by
  cases n with
  | zero =>
    have hh := ext_zero (π:=π) (ι:=ι) w
    rw [hp,map_zero] at hh
    exact ⟨0,map_zero _,by rw [map_zero,sub_zero,← hh];exact Submodule.zero_mem _⟩
  | succ n => exact s.pure_kernel d reg n hp hw

theorem thick_kernel (n : ℕ) {w : Λ n}
    (hp : (p n) w ∈ multiples (⋀[R]^n P) (d e) (d f) ⊔ multiples (⋀[R]^n P) a b)
    (hw : lower d n w ∈ multiples (prior R Q n) a b) :
    w ∈ (window d n).thickBound a b := by
  obtain ⟨_,⟨u,v,rfl⟩,t,ht,h⟩ := Submodule.mem_sup.mp hp
  let c := (j n) t
  let z := prepend n e ((j n) u) + prepend n f ((j n) v)
  have hc : c ∈ multiples (Λ n) a b := send_multiple (j n) ht
  have hz : (p n) (w-boundary d n z-c) = 0 := by
    unfold z c
    rw [map_sub,map_sub,map_add,map_add,s.contract_axis,s.swap.contract_axis,
      s.ext_left,s.ext_left,s.ext_left,← h,add_sub_cancel_left,sub_self]
  have hb : lower d n (w-boundary d n z-c) ∈ multiples (prior R Q n) a b := by
    rw [map_sub,map_sub,lower_square,sub_zero]
    exact Submodule.sub_mem _ hw (send_multiple _ hc)
  obtain ⟨q,_,hq⟩ := s.exact_projection d reg n hz hb
  have hh : w-boundary d n (z+q) ∈ multiples (Λ n) a b := by
    rw [map_add,show w - (boundary d n z + boundary d n q) =
      (w - boundary d n z - c - boundary d n q) + c by abel]
    exact Submodule.add_mem _ hq hc
  obtain ⟨l,r,hr⟩ := hh
  exact ⟨-r,l,z+q,by rw [smul_neg,sub_neg_eq_add]; exact sub_eq_iff_eq_add.mp hr⟩

end Split
end KoszulExterior
end
