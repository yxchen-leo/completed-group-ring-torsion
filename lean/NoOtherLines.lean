module

public import PowerLattice
public import LineRank

/-!
Every other line meets the explicit lattice in rank at most one.
Collinearity gives equality of the two coefficient matrices, so a single
integer coordinate determines a word on the line.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open IntegralLines
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
    (u : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p

def verticalAxis (p : ℕ) [Fact p.Prime] : Lines p :=
  generated ((0,1) : PadicInt p × PadicInt p) (by simp)

theorem horizontal_iff (x : G) : x ∈ U u (horizontalAxis p) ↔ (u x).2 = 0 := by
  refine ⟨fun hx => ?_,horizontal_mem u _⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((on_line u _ _).mp hx)
  have he := congrArg Prod.snd ha
  change a * algebraMap D (Padic p) 0 = algebraMap D (Padic p) (u x).2 at he
  rw [map_zero,mul_zero] at he
  exact IsFractionRing.injective D (Padic p) (he.symm.trans (map_zero _).symm)

theorem vertical_iff (x : G) : x ∈ U u (verticalAxis p) ↔ (u x).1 = 0 := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((on_line u _ _).mp hx)
    have he := congrArg Prod.fst ha
    change a * algebraMap D (Padic p) 0 = algebraMap D (Padic p) (u x).1 at he
    rw [map_zero,mul_zero] at he
    exact IsFractionRing.injective D (Padic p) (he.symm.trans (map_zero _).symm)
  intro h
  rw [on_line]
  have he : u x = (u x).2 • (0,1) := by apply Prod.ext <;> simp [h]
  rw [he,inc_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem collinear {l : Lines p} (x y : U u l) (hx : u x.val ≠ 0) :
    (u x.val).1 * (u y.val).2 = (u y.val).1 * (u x.val).2 := by
  obtain ⟨a,_,ha⟩ := integral_generator u l ⟨x,hx⟩
  obtain ⟨r,hr⟩ := ha x
  obtain ⟨s,hs⟩ := ha y
  rw [hr,hs]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end PlaneDiagonal
end

noncomputable section
namespace PowerPlane
open IntegralLines PlaneDiagonal Module

variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (a : Fin n → ℕ)
local notation "D" => PadicInt p
local notation "e" => embed t a

theorem off_axes (h : Independent t n) (l : Lines p) (hl : l ≠ horizontalAxis p)
    (hv : l ≠ verticalAxis p) : finrank ℤ (U e l) ≤ 1 := by
  have hi := embed_injective t a h
  suffices hs : ∃ c : U e l →ₗ[ℤ] ℤ, Function.Injective c by
    obtain ⟨c,hc⟩ := hs
    simpa using LinearMap.finrank_le_finrank_of_injective hc
  by_cases hn : ∃ x : U e l, e x.val ≠ 0
  · obtain ⟨x,hx⟩ := hn
    have nn {k : Lines p} (hk : l ≠ k) (hm : x.val ∈ U e k) : False := by
      have hz := Submodule.disjoint_def.mp (line_disjoint e l hi k hk) _ x.property hm
      exact hx (by rw [hz,map_zero])
    obtain ⟨i,hi'⟩ : ∃ i, r p a x.val i ≠ 0 := by
      by_contra! h'
      exact nn hv ((vertical_iff e _).mpr ((first_zero t a h _).mpr (funext h')))
    obtain ⟨j,hj⟩ : ∃ j, s n x.val j ≠ 0 := by
      by_contra! h'
      exact nn hl ((horizontal_iff e _).mpr ((second_zero t a h _).mpr (funext h')))
    let c := (LinearMap.proj j).comp ((s n).comp (U e l).subtype)
    refine ⟨c,(injective_iff_map_eq_zero c).mpr ?_⟩
    intro y hy
    have he := product_unique t h (x := r p a x.val) (y := s n y.val)
      (z := r p a y.val) (w := s n x.val) (collinear e x y hx)
    have hr : r p a y.val = 0 := by
      funext k
      have hh := he k j
      rw [show s n y.val j = 0 from hy,mul_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right hj
    have hs : s n y.val = 0 := by
      funext k
      have hh := he i k
      rw [hr,Pi.zero_apply,zero_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hi'
    apply Subtype.ext
    exact hi ((Prod.ext ((first_zero t a h _).mpr hr)
      ((second_zero t a h _).mpr hs) : e y.val = 0).trans (map_zero _).symm)
  push Not at hn
  exact ⟨0,fun x y _ => Subtype.ext (hi ((hn x).trans (hn y).symm))⟩

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
theorem off_rank (h : Independent t n) (l : Lines p) (hl : l ≠ horizontalAxis p)
    (hv : l ≠ verticalAxis p) : finrank D (W e l) ≤ 1 := by
  by_contra! he
  exact (show ¬ (3 : ℕ) ≤ 1 by decide)
    ((rank_cost e l (embed_injective t a h) he).trans (off_axes t a h l hl hv))

end PowerPlane
end
