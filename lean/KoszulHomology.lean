module

public import AcyclicProjection

/-!
A surjective chain map with acyclic kernel induces bijections of the
ordinary homology modules. The bijections are semilinear over the original
coefficient map and their values on cycles are prescribed.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior

variable {R S U V : Type} [CommRing R] [CommRing S]
    [AddCommGroup U] [AddCommGroup V] [Module R U] [Module S V]

abbrev CycleQuot (Z B : Submodule R U) := Z ⧸ B.comap Z.subtype

def classOf (Z B : Submodule R U) (z : Z) : CycleQuot Z B :=
  (B.comap Z.subtype).mkQ z

/-- The coefficient map need not be invertible. -/
def Induces (Z B : Submodule R U) (Z' B' : Submodule S V) {q : R →+* S} (f : U →ₛₗ[q] V) : Prop :=
  ∃ g : CycleQuot Z B →ₛₗ[q] CycleQuot Z' B', Function.Bijective g ∧
    ∀ z : Z, ∃ h : f z ∈ Z', g (classOf Z B z) = classOf Z' B' ⟨f z,h⟩

theorem induces_of {Z B : Submodule R U} {Z' B' : Submodule S V} {q : R →+* S}
    (f : Z →ₛₗ[q] Z') (g : U →ₛₗ[q] V) (he : ∀ z : Z, (f z).val = g z)
    (ho : Function.Surjective f) (hb : ∀ z : Z, (f z).val ∈ B' ↔ z.val ∈ B) :
    Induces Z B Z' B' g := by
  let C := B.comap Z.subtype
  let C' := B'.comap Z'.subtype
  let F := C.mapQ C' f (fun z h => (hb z).mpr h)
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨y,rfl⟩ := C.mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero C).mpr ((hb y).mp
      ((Submodule.Quotient.mk_eq_zero C').mp hz))
  · intro z
    obtain ⟨y,rfl⟩ := C'.mkQ_surjective z
    obtain ⟨x,rfl⟩ := ho y
    exact ⟨C.mkQ x,rfl⟩
  intro z
  exact ⟨(he z) ▸ (f z).property,congrArg (classOf Z' B') (Subtype.ext (he z))⟩

end KoszulExterior
end

noncomputable section
namespace KoszulExterior
open Module

variable {R S P V : Type} [CommRing R] [CommRing S]
  [AddCommGroup P] [Module R P] [AddCommGroup V] [Module S V]
local notation "Λ" n:max => (⋀[R]^n P)
local notation "Ξ" n:max => (⋀[S]^n V)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000

def cycles (d : P →ₗ[R] R) (n : ℕ) := (lower d n).ker
structure Projection (q : R →+* S) (d : P →ₗ[R] R) (t : V →ₗ[S] S) where
  map : (n : ℕ) → (Λ n) →ₛₗ[q] (Ξ n)
  chain : ∀ n w, map n (boundary d n w) = boundary t n (map (n+1) w)

namespace Projection
variable {q : R →+* S} {d : P →ₗ[R] R} {t : V →ₗ[S] S} (F : Projection q d t)

theorem on_cycles (n : ℕ) (w : Λ n) (h : lower d n w = 0) :
    lower t n (F.map n w) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change boundary d n w = 0 at h
    exact (F.chain n w).symm.trans ((congrArg (F.map n) h).trans (map_zero _))

def onCycles (n : ℕ) : cycles d n →ₛₗ[q] cycles t n :=
  (F.map n ∘ₛₗ (cycles d n).subtype).codRestrict _ (fun z => F.on_cycles n z z.property)

structure Strict : Prop where
  onto : ∀ n, Function.Surjective (F.map n)
  kernel : ∀ n w, lower d n w = 0 → F.map n w = 0 →
    ∃ v, F.map (n+1) v = 0 ∧ boundary d n v = w

variable {F}

theorem Strict.lifts (h : F.Strict) (n : ℕ) : Function.Surjective (F.onCycles n) := by
  intro z
  obtain ⟨w,hw⟩ := h.onto n z.val
  cases n with
  | zero => exact ⟨⟨w,rfl⟩,Subtype.ext hw⟩
  | succ n =>
    have hz : F.map n (boundary d n w) = 0 := by
      rw [F.chain,hw]
      exact z.property
    obtain ⟨v,hv,he⟩ := h.kernel n _ (lower_square d n w) hz
    refine ⟨⟨w-v,?_⟩,Subtype.ext ?_⟩
    · change boundary d n (w-v) = 0
      rw [map_sub,he,sub_self]
    change F.map (n+1) (w-v) = _
    rw [map_sub,hw,hv,sub_zero]

theorem Strict.reflect (h : F.Strict) (n : ℕ) (z : cycles d n) :
    (F.onCycles n z).val ∈ (boundary t n).range ↔ z.val ∈ (boundary d n).range := by
  change F.map n z.val ∈ _ ↔ _
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := h.onto (n+1) u
    have hz : lower d n (z.val - boundary d n v) = 0 := by
      rw [map_sub,lower_square,sub_zero];exact z.property
    have hp : F.map n (z.val - boundary d n v) = 0 := by rw [map_sub,F.chain,hu,sub_self]
    obtain ⟨w,_,hw⟩ := h.kernel n _ hz hp
    exact ⟨w+v,by rw [map_add,hw,sub_add_cancel]⟩
  rintro ⟨u,hu⟩
  exact ⟨_,(F.chain n u).symm.trans (congrArg _ hu)⟩

theorem Strict.quasi (h : F.Strict) (n : ℕ) :
    Induces (cycles d n) (boundary d n).range (cycles t n) (boundary t n).range (F.map n) :=
  induces_of _ _ (fun _ => rfl) (h.lifts n) (h.reflect n)

end Projection
end KoszulExterior
end

noncomputable section
namespace KoszulExterior
open Module Support RingTheory.Sequence
variable {R S P I : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
    [Module.Free R P] [Module.Finite R P] [Fintype I]
    {π : P →ₗ[R] (I → R)} {ι : (I → R) →ₗ[R] P} {e f : P}

theorem Split.projection (s : Split π ι e f) (q : R →+* S) (d : P →ₗ[R] R)
    (t : (I → S) →ₗ[S] S)
    (hd : ∀ v, q (d v) = t (q ∘ π v)) (hr : IsWeaklyRegular R [d e,d f])
    (ho : Function.Surjective q)
    (hq : ∀ z, q z = 0 → z ∈ multiples R (d e) (d f)) (n : ℕ) :
    Induces (cycles d n) (boundary d n).range (cycles t n) (boundary t n).range (drop q π n) := by
  let F : Projection q d t := ⟨drop q π,drop_boundary q π hd⟩
  have h : F.Strict := ⟨s.drop_onto q ho,s.drop_kernel q d hr hq⟩
  exact h.quasi n

end KoszulExterior
end
