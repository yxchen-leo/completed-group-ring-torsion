module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
Clearing denominators in finite free coordinates. This includes passing
to a quotient after localization. The tests allow infinite systems of
generators and require no Noetherian hypothesis on the tensor.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open Module
variable {R S U V : Type} [CommRing R] [CommRing S] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module S V]

def sat (M : Submonoid R) (N : Submodule R U) : Submodule R U where
  carrier := {u | ∃ s ∈ M, s • u ∈ N}
  zero_mem' := ⟨1,M.one_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨s,hs,ha⟩ ⟨t,ht,hb⟩
    refine ⟨s*t,M.mul_mem hs ht,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm s t]
    exact N.add_mem (N.smul_mem _ ha) (N.smul_mem _ hb)
  smul_mem' := by
    rintro r a ⟨s,hs,ha⟩
    exact ⟨s,hs,by rw [smul_comm]; exact N.smul_mem _ ha⟩

theorem sat_intro {M : Submonoid R} {N : Submodule R U} {x : U} (hx : x ∈ N) :
    x ∈ sat M N := ⟨1,M.one_mem,by rwa [one_smul]⟩

theorem sat_sat {M : Submonoid R} {N : Submodule R U} {a : R} (ha : a ∈ M)
    {u : U} (hu : a • u ∈ sat M N) : u ∈ sat M N := by
  obtain ⟨s,hs,he⟩ := hu
  exact ⟨s*a,M.mul_mem hs ha,by rwa [mul_smul]⟩

theorem sat_powers {x : R} {N : Submodule R U} {u : U} :
    u ∈ sat (Submonoid.powers x) N ↔ ∃ n : ℕ, x^n • u ∈ N := by
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,h⟩
  rintro ⟨n,h⟩
  exact ⟨_,⟨n,rfl⟩,h⟩

/-- The two clearing properties for a localization followed by quotient.
They avoid any finiteness requirement on the coefficient ring. -/
structure Chart (f : R →+* S) (M : Submonoid R) (I : Ideal R) : Prop where
  numer : ∀ t : S, ∃ s ∈ M, ∃ r, f s * t = f r
  zero : ∀ r, f r = 0 → ∃ s ∈ M, s*r ∈ I

namespace Chart

theorem of_onto {f : R →+* S} {I : Ideal R} (h : Function.Surjective f)
    (hk : RingHom.ker f ≤ I) : Chart f ⊥ I := by
  refine ⟨?_,fun r hr => ⟨1,one_mem _,by rw [one_mul]; exact hk hr⟩⟩
  intro t
  obtain ⟨r,rfl⟩ := h t
  exact ⟨1,one_mem _,r,by rw [map_one,one_mul]⟩

theorem loc (M : Submonoid R) (S : Type) [CommRing S] [Algebra R S] [IsLocalization M S] :
    Chart (algebraMap R S) M ⊥ := by
  constructor
  · intro t
    obtain ⟨⟨r,s⟩,he⟩ := IsLocalization.surj M t
    exact ⟨s,s.property,r,(mul_comm _ _).trans he⟩
  intro r hr
  rw [← map_zero (algebraMap R S),IsLocalization.eq_iff_exists M S] at hr
  obtain ⟨s,hs⟩ := hr
  exact ⟨s,s.property,by rw [hs,mul_zero]; exact Ideal.zero_mem _⟩

variable {M : Submonoid R} {f : R →+* S} {I : Ideal R} (h : Chart f M I)

include h in
theorem quotient (g : R) :
    Chart ((Ideal.Quotient.mk (Ideal.span {f g})).comp f) M (I ⊔ Ideal.span {g}) := by
  constructor
  · intro t
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨s,hs,r,he⟩ := h.numer z
    exact ⟨s,hs,r,by rw [RingHom.comp_apply,RingHom.comp_apply,← map_mul,he]⟩
  intro r hr
  rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hr
  obtain ⟨b,hb⟩ := hr
  obtain ⟨s,hs,a,ha⟩ := h.numer b
  obtain ⟨t,ht,h'⟩ := h.zero (s*r-g*a) (by
    rw [map_sub,map_mul,map_mul,hb,mul_left_comm,ha,sub_self])
  refine ⟨t*s,M.mul_mem ht hs,Submodule.mem_sup.mpr
    ⟨_,h',g * (t*a),Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),?_⟩⟩
  ring

end Chart

theorem sat_bot (N : Submodule R U) : sat ⊥ N = N := by
  apply le_antisymm
  · rintro _ ⟨r,hr,h⟩
    rw [Submonoid.mem_bot.mp hr,one_smul] at h
    exact h
  exact fun _ h => sat_intro h

theorem local_test {M : Submonoid R} {N : Submodule R U} {z : U}
    (h : ∀ (P : Ideal R) [P.IsPrime], Disjoint (P : Set R) M → z ∈ sat P.primeCompl N) :
    z ∈ sat M N := by
  by_contra hn
  have he : Disjoint ((N.colon {z} : Ideal R) : Set R) M := by
    exact Set.disjoint_left.mpr (fun r hr hm =>
      hn ⟨r,hm,Submodule.mem_colon_singleton.mp hr⟩)
  obtain ⟨P,hp,hc,hd⟩ := Ideal.exists_le_prime_disjoint _ _ he
  obtain ⟨r,hr,ht⟩ := h P hd
  exact hr (hc (Submodule.mem_colon_singleton.mpr ht))

theorem pow_test {N : Submodule R U} {z : U} {x : R}
    (h : ∀ (P : Ideal R) [P.IsPrime], x ∉ P → z ∈ sat P.primeCompl N) :
    ∃ k : ℕ, x^k • z ∈ N := by
  apply sat_powers.mp
  exact local_test (fun P _ hd => h P (fun he =>
    Set.disjoint_left.mp hd he (Submonoid.mem_powers x)))

structure Extend (f : R →+* S) (U V : Type) [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module S V] where
  map : U →+ V
  smul : ∀ r u, map (r • u) = f r • map u

namespace Extend

variable {f : R →+* S} (e : Extend f U V)
    {M : Submonoid R} {I : Ideal R} (h : Chart f M I)
    {J : Type} [Fintype J] (b : Basis J R U) (c : Basis J S V)

def image (N : Submodule R U) := Submodule.span S (e.map '' (N : Set U))

theorem mem_image {N : Submodule R U} {z : U} (hz : z ∈ N) :
    e.map z ∈ e.image N := Submodule.subset_span ⟨z,hz,rfl⟩

include h in
theorem clear {N : Submodule R U} {z : V} (hz : z ∈ e.image N) :
    ∃ s ∈ M, ∃ x ∈ N, f s • z = e.map x := by
  induction hz using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨1,M.one_mem,x,hx,by rw [map_one,one_smul]⟩
  | zero => exact ⟨1,M.one_mem,0,N.zero_mem,by rw [smul_zero,map_zero]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨r,hr,a,h₁,ha⟩ := ha
    obtain ⟨s,hs,b,h₂,hb⟩ := hb
    refine ⟨r*s,M.mul_mem hr hs,_,N.add_mem (N.smul_mem s h₁) (N.smul_mem r h₂),?_⟩
    rw [map_mul,smul_add,mul_smul,mul_smul,smul_comm (f r) (f s),ha,hb,
      map_add,e.smul,e.smul]
  | smul a z _ hz =>
    obtain ⟨s,hs,x,hx,he⟩ := hz
    obtain ⟨t,ht,r,hr⟩ := h.numer a
    refine ⟨t*s,M.mul_mem ht hs,_,N.smul_mem r hx,?_⟩
    rw [map_mul,mul_smul,smul_comm (f s) a,he,← mul_smul,hr,e.smul]

variable (hb : ∀ j, e.map (b j) = c j)

include hb in
theorem coord (z : U) (j : J) : c.repr (e.map z) j = f (b.repr z j) := by
  classical
  rw [← b.sum_repr z,map_sum,map_sum,Finsupp.finsetSum_apply]
  simp only [e.smul,hb,map_smul,Finsupp.smul_apply,Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul]
  simp

include hb h in
theorem ker {N : Submodule R U} (hn : ∀ t ∈ I, ∀ u, t • u ∈ N)
    {z : U} (hz : e.map z = 0) : z ∈ sat M N := by
  rw [← b.sum_repr z]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨s,hs,he⟩ := h.zero (b.repr z j) (by
    rw [← e.coord b c hb,hz,map_zero,Finsupp.zero_apply])
  exact ⟨s,hs,by rw [← mul_smul]; exact hn _ he _⟩

include hb h in
theorem descend {N : Submodule R U} (hn : ∀ t ∈ I, ∀ u, t • u ∈ N)
    {z : U} (hz : e.map z ∈ e.image N) : z ∈ sat M N := by
  obtain ⟨s,hs,x,hx,he⟩ := e.clear h hz
  apply sat_sat hs
  have hz' : e.map (s • z - x) = 0 := by rw [map_sub,e.smul,he,sub_self]
  simpa using (sat M N).add_mem (e.ker h b c hb hn hz') (sat_intro hx)

omit [Fintype J] in
include hb in
theorem image_top : e.image ⊤ = ⊤ := by
  apply top_unique
  rw [← c.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← hb]
  exact e.mem_image Submodule.mem_top
end Extend
end SeriesLocal
end
