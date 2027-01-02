module

public import KoszulHomology
public import ChartClearing
public import LowCoordinates
public import StalkDecomposition

/-!
Detecting support by clearing cycles. Positive a n denotes homology in degree
n+1. The first two degrees also control the low-coordinate presentation.
-/

@[expose] public section
noncomputable section
namespace KoszulExterior
open Support PlaneKoszul SeriesLocal
variable {A R I U : Type} [CommRing A] [CommRing R] [AddCommGroup U] [Module R U]
  {S : Points A} {g : A →+* R} {t : A}

theorem support_criterion (Z B : Submodule R U)
    (h : ∀ (P : Ideal A) [P.IsPrime], t ∉ P → P ∉ S.set →
      Z ≤ sat (P.primeCompl.map g) B) :
    S.On g (CycleQuot Z B) t := by
  intro P hp ht m hm
  by_contra hn
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨_,⟨a,ha,rfl⟩,hu⟩ := h P ht hn u.property
  apply ha
  apply hm
  change g a • (Submodule.Quotient.mk u : CycleQuot Z B) = 0
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  exact hu

variable [Fintype I] {a : I → R}

abbrev Positive (a : I → R) (n : ℕ) :=
  CycleQuot (boundary (form a) n).ker (boundary (form a) (n+1)).range

def Detected (S : Points A) (g : A →+* R) (a : I → R) (t : A) : Prop :=
  ∀ (P : Ideal A) [P.IsPrime], t ∉ P → P ∉ S.set → ∀ n : ℕ,
    (boundary (form a) n).ker ≤ sat (P.primeCompl.map g) (boundary (form a) (n+1)).range

namespace Detected
variable (H : Detected S g a t)
include H

theorem all (n : ℕ) : S.On g (Positive a n) t :=
  support_criterion _ _ fun P _ ht hn => H P ht hn n

theorem first : S.On g (low (form a)).First t := by
  apply support_criterion
  intro P hp ht hn z hz
  let e := (exteriorPower.oneEquiv R (I → R)).symm
  obtain ⟨s,hs,w,hw⟩ := H P ht hn 0 (show e z ∈ (boundary (form a) 0).ker from by
    rw [LinearMap.mem_ker,lower_one,show form a z = 0 from hz,map_zero])
  rw [lower_two] at hw
  refine ⟨s,hs,w,e.injective ?_⟩
  rw [map_smul];exact hw

theorem second : S.On g (low (form a)).upper.First t := by
  apply support_criterion
  intro P hp ht hn w hw
  obtain ⟨s,hs,he⟩ := H P ht hn 1 (show w ∈ (boundary (form a) 1).ker from by
    rw [LinearMap.mem_ker,lower_two,show differential (form a) w = 0 from hw,map_zero])
  rw [← third_eq] at he
  exact ⟨s,hs,⟨_,he⟩,rfl⟩

end Detected
end KoszulExterior
end
