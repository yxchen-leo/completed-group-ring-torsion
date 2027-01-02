module

public import AdaptedLines

/-!
Regularity in the full tensor chart. The precision and the line thickness
precede the ratio for the first vector on the line and all transverse ratios.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open Module IntegralLines RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis J ℤ G)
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
open RingTheory.Sequence
variable {I K : Type} [Fintype I] [Fintype K]
  (i : Bool) (s : PadicInt p) (c : Basis (Option I ⊕ Option K) ℤ G)
  (hc : Adapted e i s c)

local notation "α" => c (Sum.inr none)
local notation "w" => special (graph i s)
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "X₀" => fl (direction (e α))
variable {R : Type} [CommRing R] (g : Full (PadicInt p) →+* R)

include hc in
omit [Fintype J] [Fintype K] in
theorem regular_frame (hg : LineChart p (w) g) (a n : ℕ) :
    IsWeaklyRegular R (g ((p:T)^a) :: g ((X₀)^n) :: g (δ α) ::
      Finset.univ.toList.map (fun j => g (δ (c (.inl j))))) := by
  let P := Ideal.span {w}
  let : P.IsPrime := graph_is_prime i s
  have hi := independent_off e P ⟨!i,fun h => graph_transverse i s (Ideal.le_radical h)⟩
    (i:=i) (s:=s) (Ideal.subset_span (Set.mem_singleton _)) (c ∘ Sum.inl) hc.1
  obtain ⟨u,hu,he⟩ := hc.2.2.1
  have hf : reduced p (letters e) (Multiplicative.ofAdd α) - 1 = special (u • graph i s) := by
    rw [reduced_apply,letters_apply,← he,special,direction,map_sub,map_one]
  rw [map_pow,map_natCast,map_pow]
  have hr := precision_block (R:=R) (letters e) (Multiplicative.ofAdd ∘ c ∘ Sum.inl) (w) g
    hg (special_nonzero (graph_ne i s)) (Multiplicative.ofAdd α)
    (hf.symm ▸ special_dvd _ u) (hf.symm ▸ special_pow_dvd _ hu)
    hi Finset.univ.nodup_toList a n
  exact hr

end PlaneDiagonal
end
