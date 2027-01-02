module

public import OpenOne

/-!
Identification of the numerator construction of punctured H₁ with that
of the specialized complex. The map commutes with change of denominator.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap

variable {R S T P L Q T' P' L' Q' : Type} [CommRing R] [CommRing S]
  [AddCommGroup T] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [Module R T] [Module R P] [Module R L] [Module R Q]
  [AddCommGroup T'] [AddCommGroup P'] [AddCommGroup L'] [AddCommGroup Q']
  [Module S T'] [Module S P'] [Module S L'] [Module S Q']
  {K : Low R T P L Q} {K' : Low S T' P' L' Q'} {x y q : R} {f : R →+* S}

structure Specializes (K : Low R T P L Q) (K' : Low S T' P' L' Q')
    (x y q : R) (f : R →+* S) (F : (P × P × L) →ₛₗ[f] (P' × P' × L')) : Prop where
  onto : ∀ i w, w ∈ K'.near (f x) (f y) 0 i → ∃ z ∈ K.near x y q i, F z = w
  natural : ∀ i z, F (shift x y i z) = shift (f x) (f y) i (F z)
  cycle : ∀ i z, z ∈ K.near x y q i → F z ∈ K'.near (f x) (f y) 0 i
  bound : ∀ i z, z ∈ K.near x y q i → (F z ∈ K'.discarded (f x) (f y) 0 i ↔ z ∈ K.discarded x y q i)

namespace Specializes
variable {F : (P × P × L) →ₛₗ[f] (P' × P' × L')}
  (C : Specializes K K' x y q f F)
include C

def raw (i : ℕ) : K.near x y q i →ₛₗ[f] K'.near (f x) (f y) 0 i :=
  (F.comp (K.near x y q i).subtype).codRestrict _ fun z => C.cycle i z.val z.property

def atOne (i : ℕ) : K.HOne x y q i →ₛₗ[f] K'.HOne (f x) (f y) 0 i :=
  (K.relations x y q i).mapQ (K'.relations (f x) (f y) 0 i) (C.raw i)
    (fun z hz => (C.bound i z.val z.property).mpr hz)

theorem atOne_mk (i : ℕ) (z : K.near x y q i) :
    C.atOne i (Submodule.Quotient.mk z) = Submodule.Quotient.mk (C.raw i z) := rfl

theorem atOne_shift (i j : ℕ) (h : i ≤ j) (z : K.near x y q i) :
    C.raw j (K.moveOne x y q i j h z) =
      K'.moveOne (f x) (f y) 0 i j h (C.raw i z) :=
  Subtype.ext (C.natural (j-i) z.val)

theorem induced : ∃ g : K.OpenOne x y q →ₛₗ[f] K'.OpenOne (f x) (f y) 0,
    ∀ i z, g (K.oneAt x y q i (Submodule.Quotient.mk z)) =
      K'.oneAt (f x) (f y) 0 i (Submodule.Quotient.mk (C.raw i z)) := by
  let := Module.compHom (K'.OpenOne (f x) (f y) 0) f
  let a (i : ℕ) := (K'.oneAt (f x) (f y) 0 i).comp (C.atOne i)
  let b (i : ℕ) : K.HOne x y q i →ₗ[R] K'.OpenOne (f x) (f y) 0 :=
    { toFun := a i
      map_add' := map_add (a i)
      map_smul' := map_smulₛₗ (a i) }
  have hb (i j : ℕ) (h : i ≤ j) (z : K.HOne x y q i) :
      b j (K.pushOne x y q i j h z) = b i z := by
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change a j _ = a i _
    rw [pushOne_mk]
    simp only [a,comp_apply,atOne_mk,atOne_shift,one_same]
  let t := Module.DirectLimit.lift R ℕ _ _ b hb
  refine ⟨{ toFun := t, map_add' := map_add t, map_smul' := map_smul t },?_⟩
  intro i z
  change t _ = _
  unfold t oneAt
  erw [Module.DirectLimit.lift_of]
  rfl

theorem bijective :
    ∃ g : K.OpenOne x y q →ₛₗ[f] K'.OpenOne (f x) (f y) 0,
      Function.Bijective g ∧ ∀ i z, g (K.oneAt x y q i (Submodule.Quotient.mk z)) =
        K'.oneAt (f x) (f y) 0 i (Submodule.Quotient.mk (C.raw i z)) := by
  obtain ⟨g,hg⟩ := C.induced
  refine ⟨g,⟨?_,?_⟩,hg⟩
  · let : AddCommGroup (K.OpenOne x y q) := Module.addCommMonoidToAddCommGroup R
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨i,w,rfl⟩ := K.one_rep x y q z
    rw [hg] at hz
    obtain ⟨j,h,ht⟩ := Module.DirectLimit.of.zero_exact hz
    rw [pushOne_mk,← C.atOne_shift,Submodule.Quotient.mk_eq_zero] at ht
    have hd := (C.bound j (K.moveOne x y q i j h w).val (K.moveOne x y q i j h w).property).mp ht
    have hd' : K.moveOne x y q i j h w ∈ K.relations x y q j := hd
    rw [← K.one_same x y q i j h w,(Submodule.Quotient.mk_eq_zero _).mpr hd',map_zero]
  intro z
  obtain ⟨i,w,rfl⟩ := K'.one_rep (f x) (f y) 0 z
  obtain ⟨v,ha,hv⟩ := C.onto i w.val w.property
  let u : K.near x y q i := ⟨v,ha⟩
  have hu : C.raw i u = w := Subtype.ext hv
  exact ⟨_,(hg i u).trans (by rw [hu])⟩

end Specializes
end Support.Low
end
