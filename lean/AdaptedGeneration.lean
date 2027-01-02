module

public import LiftMarked
public import StalkRepresentatives
public import JetWords
public import AdaptedRegular
public import FirstDirection

/-!
Integral numerator generation at the actual line prime in any full word basis.
The same adapted frame supplies representatives at every thickness.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis J ℤ G)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "δ" => SeriesLocal.diff D (letters e)
local notation "d" => form (δ ∘ b)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000
open RingTheory.Sequence
variable {I K : Type} [Fintype I] [Fintype K]
  (i : Bool) (s : PadicInt p) (c : Basis (Option I ⊕ Option K) ℤ G)
  (hc : Adapted e i s c)

local notation "α" => c (Sum.inr none)
local notation "w" => special (graph i s)
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "X₀" => fl (direction (e α))


variable [LinearOrder J] {a : ℕ} {r : Full (PadicInt p) →+* Full (ZMod (p^a))}

include hc in
theorem adapted_generation (hr : FullReduction (PadicInt.toZModPow a) r)
    (ho : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p:T)^a}) :
    GeneratedAt (δ ∘ b) r (leftPoint i s) (fl) (direction (e α)) (jetWords e b α) := by
  intro n z hz
  obtain ⟨F,hF⟩ := words b D (letters e)
  obtain ⟨t,ht⟩ := jets_for e b («α»:=α) (γ:=c ∘ Sum.inr ∘ some) hc.2.2.2 n F hF
  let g : T →+* AtLine i s := algebraMap T (AtLine i s)
  have hg := local_chart i s
  have hreg := regular_frame (R:=AtLine i s) e i s c hc g hg a n
  have hx := first_regular (J:=J) e i s c hc a n hr
  have h := marked_after_cuts («T»:=AtLine i s) b c hF t (jetWords e b α n) r (X:=(X₀)^n)
    (fun _ hu => hu.1) ht ho hk hg.1 (Chart.loc (denominators i s) (AtLine i s))
    hreg hx z hz
  obtain ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,v,hv,hv'⟩ := h
  exact ⟨u,hu,v,hv,hv'⟩

end PlaneDiagonal
end
