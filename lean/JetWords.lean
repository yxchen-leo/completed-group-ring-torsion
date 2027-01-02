module

public import LineComparison

/-!
Integral corrected words, retaining both the lattice components and
the order of divisibility along the chosen (possibly nonprimitive) direction.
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
local notation "L" => (PadicInt p ⊗[ℤ] G)
local notation "δ" => SeriesLocal.diff D (letters e)
local notation "d" => form (δ ∘ b)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000

/-- All word representatives corrected along α. The correction is required
to have the specified diagonal value as well as the stated order. -/
def jetWords (α : G) (n : ℕ) : Set (J → T) :=
  {v | fl (direction (e α)) ^ n ∣ d v ∧
    ∃ (F : G → J → T) (_ : Words b (δ) F) (γ : G) (c : D) (t : T),
      e γ = c • e α ∧ diag D t = C c ∧ v = F γ - t • F α}

theorem jets_for {K : Type} {α : G} {γ : K → G}
    (h : ∀ i, ∃ c : D, e (γ i) = c • e α) (n : ℕ) (F : G → J → T)
    (hF : Words b (δ) F) :
    ∃ t : K → T, ∀ i, F (γ i) - t i • F α ∈ jetWords e b α n := by
  choose c hc using h
  choose t ht hu using fun i => line_jet e (c i) (hc i) _ (dvd_refl _) n
  refine ⟨t,fun i => ⟨?_,F,hF,γ i,c i,t i,hc i,ht i,rfl⟩⟩
  rw [map_sub,map_smul,hF.eval,hF.eval,smul_eq_mul]
  exact hu i

theorem jet_discrepancy {α : G} {n : ℕ} {z : J → T} (hz : z ∈ jetWords e b α n) :
    ∃ (γ : G) (c : D) (_ : e γ = c • e α),
      ∀ i : J, diag D (z i) = (b.repr γ i : A) - C c * (b.repr α i : A) := by
  obtain ⟨_,F,hF,γ,c,t,h,ht,rfl⟩ := hz
  have H (x : G) (i : J) : diag D (F x i) = (b.repr x i : A) :=
    (congrFun (hF.diagonal (diag D) (fun z => diag_ratio (letters e) _) x) i).trans
      (coords_apply b x i)
  refine ⟨γ,c,h,fun i => ?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,ht,H,H]

end PlaneDiagonal
end
