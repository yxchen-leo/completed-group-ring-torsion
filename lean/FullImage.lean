module

public import FullTest
public import ExteriorReading
public import SupportedDetection

/-!
A criterion for the image of supported homology in the full
exterior module. No compatible choice of sections as the
denominator varies is needed.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module PrincipalParts Support RingTheory.Sequence
open scoped TensorProduct
variable {A E D P Q V W I J : Type} [CommRing A] [CommRing E] [Algebra A E]
  [CommRing D] [Algebra D A] [AddCommGroup V] [Module D V]
  [AddCommGroup W] [Module D W] [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
  [Module A Q] [IsScalarTower A E Q] [Module A P] [IsScalarTower A E P]
  {π : Q →ₗ[E] P} {ι : P →ₗ[E] Q} {e h : Q}
  {d : Q →ₗ[E] E} {x y : A} {μ : E →ₐ[A] A}
local notation "l" => algebraMap A E

structure Controlled (π : Q →ₗ[E] P) (ι : P →ₗ[E] Q) (e h : Q) (d : Q →ₗ[E] E)
    (x y : A) (μ : E →ₐ[A] A) : Prop where
  split : Split π ι e h
  zero : ∀ z, μ (d z) = 0
  regular : ∀ i, IsWeaklyRegular E [l x ^ i,l y ^ i]
  pair : ∀ i, OnSupport E (d e) (d h) (l x ^ i) (l y ^ i)
  reduce : ∀ i t, atLevel x y i (μ t) = 0 →
    t ∈ multiples E (d e) (d h) ⊔ multiples E (l x ^ i) (l y ^ i)

namespace Controlled
variable [Free E Q] [Module.Finite E Q] [Free E P] [Module.Finite E P]
  (H : Controlled π ι e h d x y μ) (b : Basis J D W) (c : Basis J E Q)

include H

omit [Module A P] [IsScalarTower A E P] in
theorem detects (n : ℕ) : (window d n).Detects x y
    (readTop x y μ (b.exteriorPower n) (c.exteriorPower n)) where
  vanishes i z := full_test H.split H.zero n i _ _ (H.regular i) (H.pair i) (H.reduce i) z
  grows := readTop_grows _ _ _ _ _

omit [Module A P] [IsScalarTower A E P] in
theorem descent (n i : ℕ) (s : P →ₗ[E] Q)
    (hs : π.comp s = LinearMap.id) (hd : ∀ z, d (s z) ∈ multiples E (l x ^ i) (l y ^ i))
    (w : ⋀[E]^n Q) (hw : w ∈ (window d n).thickCycles (l x ^ i) (l y ^ i)) :
    readTop x y μ (b.exteriorPower n) (c.exteriorPower n) i w =
      readTop x y μ (b.exteriorPower n) (c.exteriorPower n) i
        (exteriorPower.map n s (exteriorPower.map n π w)) := by
  obtain ⟨u,v,h⟩ := hw
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply thick_zero H.zero
  apply H.split.thick_kernel d (H.pair i)
  · rw [map_sub,← LinearMap.comp_apply,← exteriorPower.map_comp,hs,exteriorPower.map_id,
      LinearMap.id_apply,sub_self]
    exact Submodule.zero_mem _
  rw [map_sub]
  refine Submodule.sub_mem _ ⟨v,-u,?_⟩ (pre_derivative d s hd n _)
  rw [smul_neg,← sub_eq_add_neg]
  exact h

omit [Module A P] [IsScalarTower A E P] [Module A Q] [IsScalarTower A E Q] [Free E P] [Module.Finite E P] in
theorem lift (n i : ℕ) (s : P →ₗ[E] Q)
    (hd : ∀ z, d (s z) ∈ multiples E (l x ^ i) (l y ^ i))
    (w : ⋀[E]^n P) :
    ∃ z : (window d n).cycles (l x ^ i) (l y ^ i), z.val.2.2.2 = exteriorPower.map n s w := by
  obtain ⟨a,b',hb⟩ := pre_derivative d s hd n w
  refine (window d n).lift_cycle (regular_module (H.regular i) (beforeTwo E Q n)).2 ⟨-b',a,?_⟩
  rw [smul_neg,sub_neg_eq_add]
  exact hb

variable [Algebra D E] [IsScalarTower D A E] [Module D Q] [IsScalarTower D E Q]

theorem full_image (r : Basis I D V) (t : Basis I E P) (g : V →ₗ[D] W)
    (u : W →ₗ[D] Q) (hu : ∀ i, u (b i) = c i)
    (hs : ∀ k, ∃ s : P →ₗ[E] Q, π.comp s = LinearMap.id ∧
      (∀ z, d (s z) ∈ multiples E (l x ^ k) (l y ^ k)) ∧
      ∀ i, Congruent x y μ k (s (t i)) (u (g (r i)))) (n : ℕ) :
    (H.detects b c n).comparison.range = (onExterior x y n g).range := by
  apply Low.Detects.image
  · intro k w hw
    obtain ⟨s,hl,hd,hc⟩ := hs k
    exact ⟨_,(read_corrected n b c r t g u hu s hc (exteriorPower.map n π w)).symm.trans
      (H.descent b c n k s hl hd w hw).symm⟩
  rintro _ ⟨z,rfl⟩
  let := Module.compHom (↥(⋀[E]^n P)) (algebraMap D A)
  let := IsScalarTower.of_compHom D A (↥(⋀[E]^n P))
  let q := (r.exteriorPower n).constr D (t.exteriorPower n)
  obtain ⟨k,w,rfl⟩ := readTop_surj x y μ (r.exteriorPower n) (t.exteriorPower n)
    q ((r.exteriorPower n).constr_basis D (t.exteriorPower n)) z
  obtain ⟨s,_,hd,hc⟩ := hs k
  obtain ⟨z,hz⟩ := H.lift n k s hd w
  exact ⟨k,z,by rw [hz,read_corrected n b c r t g u hu s hc]⟩

end Controlled
end KoszulExterior
end
