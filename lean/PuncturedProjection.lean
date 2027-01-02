module

public import ExactAxes
public import OpenZero

/-!
At fixed denominators a punctured zero-cycle is a boundary
exactly when its projection is. This transports cancellation back
to the full presentation.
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


def openChain (z : R × R × P) : S × S × V := (f z.1,f z.2.1,π.one.map z.2.2)

theorem chain_shift (x y : R) (i : ℕ) (z : R × R × P) :
    π.openChain (shift x y i z) = shift (f x) (f y) i (π.openChain z) := by
  simp only [openChain,shift,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,
    map_mul,map_pow,π.one.smul]

theorem chain_mul (q : R) (z : R × R × P) :
    π.openChain (q • z) = f q • π.openChain z := by
  simp only [openChain,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,π.one.smul,Prod.smul_mk]

namespace Exact
variable {π} (H : π.Exact) (x y : R)
include H

theorem open_iff (i : ℕ) (z : R × R × P) (hz : z ∈ (low d).openCycles (x^i) (y^i)) :
    z ∈ ((low d).diff x y i).range ↔
    π.openChain z ∈ ((low δ).diff (f x) (f y) i).range := by
  obtain ⟨a,b,t⟩ := z
  change d t = x^i • b - y^i • a at hz
  constructor
  · rintro ⟨⟨u,v,w⟩,he⟩
    rw [← he]
    refine ⟨(π.one.map u,π.one.map v,π.two.map w),?_⟩
    simp only [Low.diff_apply,openChain,low,π.chain,π.commute,map_sub,π.one.smul,map_pow]
  rintro ⟨⟨u,v,w⟩,he⟩
  change (δ u,δ v,(f x)^i • v - (f y)^i • u - differential δ w) =
    (f a,f b,π.one.map t) at he
  rw [Prod.mk.injEq,Prod.mk.injEq] at he
  obtain ⟨s,hs,h₁⟩ := H.first _ _ he.1
  obtain ⟨r,hr,h₂⟩ := H.first _ _ he.2.1
  obtain ⟨q,hq,_⟩ := H.second (x^i • r - y^i • s - t) w
    (by rw [map_sub,map_sub,map_smul,map_smul,hs,hr,hz,sub_self])
    (by rw [map_sub,map_sub,π.one.smul,π.one.smul,map_pow,map_pow,h₁,h₂,← he.2.2,sub_sub_cancel])
  refine ⟨(s,r,q),?_⟩
  change (d s,d r,x^i • r - y^i • s - differential d q) = _
  rw [hs,hr,hq,sub_sub_cancel]

omit H in
theorem open_cycle (p : R) (hp : IsSMulRegular R p) (i : ℕ) (z : R × R × P)
    (hz : p • z ∈ ((low d).diff x y i).range) : z ∈ (low d).openCycles (x^i) (y^i) := by
  obtain ⟨w,hw⟩ := hz
  have hc := ((low d).openDiff (x^i) (y^i) w).property
  change (low d).diff x y i w ∈ _ at hc
  rw [hw] at hc
  change d (p • z.2.2) = x^i • p • z.2.1 - y^i • p • z.1 at hc
  rw [map_smul,smul_comm _ p,smul_comm _ p,← smul_sub] at hc
  exact hp hc

theorem cancel (p : R) (hp : IsSMulRegular R p)
    (h : ∀ i z, f p • z ∈ ((low δ).diff (f x) (f y) i).range →
      ∃ k, shift (f x) (f y) k z ∈ ((low δ).diff (f x) (f y) (i+k)).range)
    (i : ℕ) (z : R × R × P) (hz : p • z ∈ ((low d).diff x y i).range) :
    ∃ k, shift x y k z ∈ ((low d).diff x y (i+k)).range := by
  have hc := open_cycle x y p hp i z hz
  have he := (H.open_iff x y i _ (Submodule.smul_mem _ p hc)).mp hz
  rw [π.chain_mul] at he
  obtain ⟨k,hk⟩ := h i _ he
  refine ⟨k,(H.open_iff x y _ _ ((low d).cycle_shift x y i k hc)).mpr ?_⟩
  rwa [π.chain_shift]

end Exact
end ComplexMap
end SeriesLocal
end
