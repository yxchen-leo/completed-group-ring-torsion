module

public import OneVariableCharacters
public import OneVariableBalance
public import LocalizedSuffix
public import FaithfulLocalization

/-!
The localized one-dimensional Koszul complex over the residue field
is exact in all positive degrees. In degree one the denominator can be
cleared over the original polynomial tensor product.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open SeriesLocal DiagonalRegular RingTheory.Sequence PlaneAlgebra RingBalance KoszulExterior Module
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
  (a : Option I → PadicInt p) (ha : LinearIndependent ℤ a) (hu : a none = 1)
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Unit (ZMod p)
local notation "T" => (S ⊗[ZMod p] S)
local notation "E" => Both Unit (ZMod p)
local notation "x" => (MvPowerSeries.X () : S)
local notation "u" => lft k S x
local notation "v" => Multiplicative.ofAdd ∘ a
local notation "d" => ratio k (symbolMod p) ∘ v
local notation "t" => first k Unit x
local notation "L" => Localization.Away t
local notation "g" => algebraMap E L

set_option maxHeartbeats 360000
set_option synthInstance.maxSize 1024

include ha in
theorem regular_raw {l : List (Option I)} (hl : l.Nodup) :
    IsWeaklyRegular (Localization.Away u)
      (l.map ((algebraMap T (Localization.Away u)) ∘ d)) := by
  let m := algebraMap T (Localization.Away u)
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let P : Ideal S := ⊥
  have : P.IsPrime := by unfold P; infer_instance
  have hi := independent_symbol ha
  have hc : Function.Injective (Ideal.Quotient.mkₐ k P) := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    intro z w h
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp h))
  have ht := hi.map (f:=Ideal.Quotient.mkₐ k P) hc.injOn
  rw [Ideal.Quotient.mkₐ_eq_mk] at ht
  refine left_regular_block k (symbolMod p) v P m
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers u)))
    ?_ hi (Or.inl ht) hl
  intro y hy
  have hz : IsUnit ((m.comp (lft k S)) x) := IsLocalization.Away.algebraMap_isUnit u
  have ht := units_away (m.comp (lft k S)) hz y (fun h => hy (Ideal.mem_bot.mpr h))
  exact ht

def remaining (B : Type) [CommRing B] (χ : Multiplicative (PadicInt p) →* MvPowerSeries Unit B) :
    I → Both Unit B := fun i => relation B χ (Multiplicative.ofAdd (a (some i)))

local notation "d₁" => remaining a k (symbolMod p)
include ha hu

theorem regular_away {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular L (l.map (g ∘ d₁)) := by
  have he : symbolMod p (v none) = 1 + x := by rw [Function.comp_apply,hu,symbolMod_generator]
  obtain ⟨q,hq,hlf,_,hδ,hk⟩ := single_projection k (symbolMod p) he
  have h := regular_raw a ha (l:=none :: l.map some) (List.nodup_cons.mpr
    ⟨by simp,hl.map (fun _ _ => Option.some.inj)⟩)
  have H := quotient_away q hq hk u («T»:=Localization.Away u)
    (l:=l.map (d ∘ some)) (by
      simp only [List.map_cons,List.map_map] at h ⊢
      exact h)
  rw [hlf,List.map_map] at H
  have hm : (g ∘ q) ∘ (d ∘ some) = g ∘ d₁ := by
    funext i
    simp only [Function.comp_apply,remaining,hδ]
  rwa [hm] at H

theorem exact_away (n : ℕ) :
    Function.Exact (boundary (form (g ∘ d₁)) (n+1)) (boundary (form (g ∘ d₁)) n) := by
  refine Rows.acyclic (Pi.basisFun L I) (form (g ∘ d₁)) Finset.univ.nodup_toList (by simp) ?_ n
  rw [show form (g ∘ d₁) ∘ (Pi.basisFun L I) = g ∘ d₁ from funext (form_basis _)]
  exact regular_away a ha hu Finset.univ.nodup_toList

open PlaneKoszul in
theorem lift_multiple [LinearOrder I] (z : I → E) (hz : form d₁ z = 0) :
    ∃ (n : ℕ) (b : ⋀[E]^2 (I → E)), differential (form d₁) b = t^n • z := by
  have he := exact_regular («d»:=form (g ∘ d₁)) (Pi.basisFun L I)
    Finset.univ.nodup_toList (by simp) (by
      rw [show (form (g ∘ d₁)) ∘ (Pi.basisFun L I) = g ∘ d₁ from funext (form_basis _)]
      exact regular_away a ha hu Finset.univ.nodup_toList)
  have hc := Chart.loc (Submonoid.powers t) L
  have ht := hc.cycles_one d₁ he.1.le (N := (differential (form d₁)).range)
    (by intro s hs w;rw [Ideal.mem_bot.mp hs,zero_smul]; exact Submodule.zero_mem _)
    le_rfl (z:=z) (by rw [hz,map_zero])
  obtain ⟨_,⟨n,rfl⟩,b,hb⟩ := ht
  exact ⟨n,b,hb⟩

end CyclicKoszul
end
