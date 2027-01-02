module

public import DropExterior
public import LowCoordinates

/-!
Specialization of ordinary Koszul terms through degree three.
In every exterior degree the kernel is exactly scalar multiples.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module Support PlaneKoszul
variable {R S I : Type} [CommRing R] [CommRing S] (f : R →+* S)
  (ho : Function.Surjective f) (q : R) (hk : RingHom.ker f = Ideal.span {q})
local notation "U" => I → R
local notation "V" => I → S
local notation "L" n:max => (⋀[R]^n (I → R))
local notation "M" n:max => (⋀[S]^n (I → S))

include hk in
theorem coefficient_zero (z : R) : f z = 0 ↔ q ∣ z := by
  rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]

include hk in
theorem vector_zero (z : U) : f ∘ z = 0 ↔ ∃ w, z = q • w := by
  constructor
  · intro hz
    choose w hw using fun i => (coefficient_zero f q hk (z i)).mp (congrFun hz i)
    exact ⟨w,funext hw⟩
  rintro ⟨w,rfl⟩
  exact funext fun i => (coefficient_zero f q hk _).mpr (dvd_mul_right q (w i))

include hk in
theorem send_zero [Fintype I] [LinearOrder I] (n : ℕ) (z : L n) :
    send f n z = 0 ↔ ∃ w, z = q • w := by
  constructor
  · intro hz
    let b := (Pi.basisFun R I).exteriorPower n
    have h (i : Set.powersetCard I n) : q ∣ b.repr z i := by
      rw [← coefficient_zero f q hk]
      unfold b
      rw [← send_repr,hz,map_zero]
      rfl
    choose w hw using h
    refine ⟨∑ i, w i • b i,?_⟩
    conv => lhs; rw [← b.sum_repr z]
    simp only [hw,mul_smul,Finset.smul_sum]
  rintro ⟨w,rfl⟩
  rw [map_smulₛₗ,(coefficient_zero f q hk q).mpr dvd_rfl,zero_smul]

variable {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S} (hd : ∀ v, f (d v) = d' (f ∘ v))
include hd

theorem send_differential (w : L 2) :
    f ∘ differential d w = differential d' (send f 2 w) := by
  have h := send_boundary f hd 1 w
  rw [lower_two,lower_two] at h
  apply (exteriorPower.oneEquiv S (I → S)).symm.injective
  refine Eq.trans ?_ h
  exact (send_pure f 1 (fun _ => differential d w)).symm

def sendThird (hd : ∀ v, f (d v) = d' (f ∘ v)) (v : third d) : third d' := by
  refine ⟨send f 2 v.val,?_⟩
  have h := (third_eq _).le v.property
  rw [third_eq]
  obtain ⟨w,hw⟩ := h
  exact ⟨_,(send_boundary f hd 2 w).symm.trans (congrArg _ hw)⟩

include ho in
theorem third_onto : Function.Surjective (sendThird f hd) := by
  intro v
  have h := (third_eq _).le v.property
  obtain ⟨w,hw⟩ := h
  obtain ⟨z,rfl⟩ := send_onto f ho 3 w
  refine ⟨⟨boundary d 2 z,?_⟩,Subtype.ext ((send_boundary f hd 2 z).trans hw)⟩
  rw [third_eq]
  exact ⟨_,rfl⟩

end KoszulExterior
end
