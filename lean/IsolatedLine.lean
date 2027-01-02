module

public import LineRepresentatives
public import IsolatedGerms

/-!
Every stalk class admits an integral punctured representative on the
larger support. Its reduction is zero off that single line.
-/

@[expose] public section
noncomputable section
namespace KoszulExterior
open Support PlaneKoszul SeriesLocal

theorem two_supports {A R I : Type} [CommRing A] [CommRing R] [Fintype I]
    {S : Points A} {g : A →+* R} {a : I → R} {x y : A} {P : S.set}
    (hx : ∀ Q : S.set, x ∈ Q.val → Q = P) (hy : y ∉ P.val)
    (h : Detected S g a x) (h' : Detected S g a y) :
    (low (form a)).StalkData S g x y := by
  refine ⟨?_,h.first,h'.first,h.second⟩
  intro Q
  by_cases he : x ∈ Q.val
  · rw [hx Q he]; exact Or.inr hy
  · exact Or.inl he

end KoszulExterior
end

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

omit [Fintype I] [LinearOrder I] in
theorem avoids_direction (P : Ideal A) (h : x ∉ P) : ∃ i : Bool, X i ∉ P := by
  have ha := in_pair (coordAxis p false) (coordAxis p true) (e α).1 (e α).2
  rw [← build_axes,axis_parameter,axis_parameter] at ha
  by_contra! hn
  apply h
  apply (show Ideal.span {X false,X true} ≤ P from ?_) ha
  apply Ideal.span_le.mpr
  rintro _ (rfl|he')
  · exact hn _
  rw [Set.mem_singleton_iff.mp he']
  exact hn _

include he hb ho hk in
theorem support_at_direction (H : LineChoice e b P α j) :
    (low (form (r ∘ δ ∘ b))).StalkData (S) (π) (x) (X j) := by
  have hd (i : Bool) : KoszulExterior.Detected (S) (π) (r ∘ δ ∘ b) (X i) :=
    detects_lines e b he hb r ho hk i
  have ht : KoszulExterior.Detected (S) (π) (r ∘ δ ∘ b) (x) := by
    intro Q hq hx
    obtain ⟨i,hi⟩ := avoids_direction e Q hx
    exact hd i Q hi
  have h := KoszulExterior.two_supports (P:=P)
    (fun _ hx => same_point e H.1 hx H.2.1) H.2.2.1 ht (hd j)
  exact h

include he hb hr ho hk in
theorem isolated_line (H : LineChoice e b P α j) :
    Isolated (δ ∘ b) r P (fl) (x) (X j) (jetWords e b α) :=
  isolated_of_generation _ _ _ _ _ _ _ ho H.2.2.1 H.2.1
    (fun _ ht => same_point e H.1 ht H.2.1)
    (support_at_direction e b he hb ho hk H) (H.2.2.2.2 a r hr ho hk)

end PlaneDiagonal
end
