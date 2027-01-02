module

public import ChoosePoint
public import LineSupport

/-!
Every localized first homology class is a divided integral boundary with a
power of one transverse parameter as denominator. The numerator is a sum
of wedges of corrected words on this line.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module IntegralLines RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (he : Function.Injective e) (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "L" => (PadicInt p ⊗[ℤ] G)
local notation "δ" => SeriesLocal.diff D (letters e)
local notation "d" => form (δ ∘ b)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000
attribute [local instance] axesOrder
local notation "J₀" => (Bool ⊕ I)
variable {a : ℕ} {r : Full (PadicInt p) →+* Full (ZMod (p^a))}
  (hr : FullReduction (PadicInt.toZModPow a) r) (ho : Function.Surjective r)
  (hk : RingHom.ker r = Ideal.span {(p:Full (PadicInt p))^a})
  {P : (linePoints e).set} {α : G} {j : Bool}
local notation "π" => RingHom.comp r (fl)
local notation "S" => linePoints e
local notation "M" => Support.Low.First (low (form (r ∘ δ ∘ b)))
local notation "x" => direction (e α)

include he hb hr ho hk in
theorem local_representative (H : LineChoice e b P α j)
    (z : (S).Stalk (π) (M) P) :
    ∃ (n k : ℕ) (v : J₀ → T) (hv : d v = 0),
      (∃ w ∈ square (Submodule.span T (jetWords e b α (n+1))),
        differential (d) w = fl x ^ (n+1) • v) ∧
      (S).germ (π) (M) P (specialization (δ ∘ b) r v hv) = π (X j) ^ (k+1) • z := by
  have hs := (detects_lines e b he hb r ho hk j).first
  have ha := H.2.2.2.2 a r hr ho hk
  have h := represent_stalk (a:=δ ∘ b) P (fl) (x) (X j) (jetWords e b α) ho H.2.2.1 H.2.1
    (fun _ hy => same_point e H.1 hy H.2.1) hs ha z
  exact h

end PlaneDiagonal
end
