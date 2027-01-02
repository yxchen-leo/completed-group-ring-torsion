module

public import AdaptedGeneration
public import StalkIndex

/-!
Each punctured line prime admits a single choice of equation and transverse
coordinate working at all thicknesses. The ambient word basis is arbitrary.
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

/-- One line equation and one transverse parameter work simultaneously
for every precision and for arbitrary choices of the reduction map. -/
def LineChoice (P : (linePoints e).set) (α : G) (j : Bool) : Prop :=
  e α ≠ 0 ∧ direction (e α) ∈ P.val ∧ X j ∉ P.val ∧ area (e α) (coordAxis p j) ≠ 0 ∧
  ∀ (a : ℕ) (r : T →+* Full (ZMod (p^a))),
    FullReduction (PadicInt.toZModPow a) r → Function.Surjective r →
    RingHom.ker r = Ideal.span {(p:T)^a} →
    GeneratedAt (δ ∘ b) r P.val (fl) (direction (e α)) (jetWords e b α)

theorem choose_point [LinearOrder J] (he : Function.Injective e) (hd : DenseRange e)
    (P : (linePoints e).set) : ∃ α j, LineChoice e b P α j := by
  let := Free.of_basis b
  let := Module.Finite.of_basis b
  obtain ⟨Q,hq,ht,⟨u,hu,hs⟩,hP⟩ := P.property
  obtain ⟨i,s,r,hr,h⟩ := factor_graph hu
  have hQ : Q = Ideal.span {special (graph i s)} := by
    obtain ⟨y,hy⟩ := special_pow_dvd (graph i s) hr
    rw [h] at hs
    exact graph_prime ht (hq.mem_of_pow_mem _ (hy.symm ▸ Q.mul_mem_right y hs))
  have h₀ : P.val = leftPoint i s := by rw [hP,hQ];rfl
  obtain ⟨I,K,_,_,c,hc⟩ := adapted_basis e i s he hd
    (fun hz => hu (by rw [hz,map_zero])) (direction_kernel e u h)
  obtain ⟨v,hv,ha⟩ := hc.2.2.1
  have hn : e (c (.inr none)) ≠ 0 := by rw [ha];exact smul_ne_zero hv (graph_ne i s)
  refine ⟨c (.inr none),!i,hn,?_,?_,first_direction e i s c hc,?_⟩
  · rw [h₀,ha]
    exact Ideal.mem_span_singleton.mpr (special_dvd _ v)
  · rw [hP,hQ,Ideal.mem_comap,residue_X]
    exact fun h' => graph_transverse i s (Ideal.le_radical h')
  intro a π hπ ho hk
  rw [h₀]
  exact adapted_generation e b i s c hc hπ ho hk

end PlaneDiagonal
end
