module

public import StalkIndex
public import DetectSupport
public import FaithfulLocalization
public import PuncturedSurjection

/-!
Support of positive Koszul homology at every precision. This descends
off-line vanishing to an actual annihilating denominator on the left.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module Support
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
open RingBalance DiagonalRegular SeriesLocal KoszulExterior PlaneKoszul
attribute [local instance] axesOrder
variable {I : Type} [Fintype I] [LinearOrder I] (b : Basis (Bool ⊕ I) ℤ G)
  (he : Function.Injective e) (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "T" => Full (PadicInt p)
local notation "fl" => lft D A
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "δ" => ratio D (letters e) ∘ v

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 720000

variable {W : Type} [CommRing W] {a : ℕ} (r : Full (PadicInt p) →+* W)
  (ho : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p:Full (PadicInt p))^a})

include he hb ho hk in
theorem on_faithful (P : Ideal S) [P.IsPrime] (hc : Function.Injective (curveChars e P))
    (n : ℕ) :
    (boundary (form (r ∘ δ)) n).ker ≤ sat ((puncturedSet P).map r)
      (boundary (form (r ∘ δ)) (n+1)).range := by
  let g := algebraMap T (Stalk P)
  have H := reduced_chart ho hk g (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (puncturedSet P))) (Chart.loc (puncturedSet P) (Stalk P))
  rw [show g ((p:T)^a) = (p:Stalk P)^a by rw [map_pow,map_natCast]] at H
  obtain ⟨f,hf,h⟩ := H
  have hz := off_line_vanishing e b P he hb hc a n
  apply clear_positive hf
  rw [show (f ∘ r ∘ δ) = ((Ideal.Quotient.mk (Ideal.span {(p:Stalk P)^a})).comp g) ∘ δ
    from funext fun i => h _]
  exact hz

include he hb ho hk in
theorem detects_lines (i : Bool) :
    Detected (linePoints e) (r.comp fl) (r ∘ δ) (X i) := by
  intro J hj ht hn n
  by_cases h : (p:A) ∈ J
  · obtain ⟨P,hp,rfl⟩ := above_special J h
    rw [Ideal.mem_comap,residue_X] at ht
    have hc := away_injective e he ⟨i,ht⟩ hn
    have hh := on_faithful e b he hb r ho hk P hc n
    have hs : (puncturedSet P).map r =
        (P.comap (residue p)).primeCompl.map (r.comp fl) :=
      Submonoid.map_map _ r.toMonoidHom (fl).toMonoidHom
    rw [hs] at hh
    exact hh
  intro w _
  have h0 : (0 : W) ∈ J.primeCompl.map (r.comp fl) := by
    refine ⟨(p:A)^a,fun hm => h (hj.mem_of_pow_mem a hm),?_⟩
    rw [RingHom.comp_apply,map_pow,map_natCast,← RingHom.mem_ker,hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact ⟨_,h0,by rw [zero_smul];exact Submodule.zero_mem _⟩

end PlaneDiagonal
end
