module

public import TransverseBlock
public import GraphLocalization

/-!
The local line lemma over the integral tensor at every pair of finite
thicknesses. Invert all left denominators outside the line prime, then
impose the precision, the line parameter and the two balanced ratios.
Compute the positive homology of the transverse block and the full
degree-two representatives in this ring.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open DiagonalRegular RingBalance RingTheory.Sequence KoszulExterior.Rows

variable {p : ℕ} [hp : Fact p.Prime] {G I J : Type} [AddCommGroup G] [Fintype I] [Fintype J]
    (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (i : Bool) (s : PadicInt p) (α β : G)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "T" => Full (PadicInt p)
local notation "χ" => letters e
local notation "w" => special (graph i s)
local notation "fl" => lft D A
local notation "F" => direction (e α)
variable {R : Type} [CommRing R] (g : Full (PadicInt p) →+* R)
local notation "δ" => SeriesLocal.diff (PadicInt p) (letters e)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 600000


/-- First localize in the left factor. The four equations then impose
the precision, the line thickness, and balancing by α and β. -/
def cuts (a n : ℕ) : List R :=
  [(p:R)^a,g (fl F)^n,g (δ α),g (δ β)]

abbrev neighborhood (a n : ℕ) := R ⧸ Ideal.ofList (cuts e α β g a n)

def lineRows (a n : ℕ) (z : G) : neighborhood e α β g a n :=
  Ideal.Quotient.mk _ (g (δ z))

variable (a n : ℕ) (η : I → G)
local notation "b" => (fun j => Option.elim j β η)
local notation "r" => lineRows e α β g a n

theorem line_regular_block (hg : LineChart p (w) g)
    {c : D} (hc : c ≠ 0) (hα : e α = c • graph i s)
    (hv : LinearIndependent ℤ (transverseMap e i s ∘ b)) :
    IsWeaklyRegular (neighborhood e α β g a n) (Finset.univ.toList.map (r ∘ η)) := by
  let P := Ideal.span {w}
  let : P.IsPrime := graph_is_prime i s
  have hv' := independent_off e P
    ⟨!i,fun h => graph_transverse i s (Ideal.le_radical h)⟩ (i:=i) (s:=s)
    (Ideal.subset_span (Set.mem_singleton _)) b hv
  let l : List (Option I) := none :: Finset.univ.toList.map some
  have hl : l.Nodup := List.nodup_cons.mpr
    ⟨by simp,Finset.univ.nodup_toList.map (Option.some_injective _)⟩
  have hf : reduced p (χ) (Multiplicative.ofAdd α) - 1 = special (c • graph i s) := by
    rw [reduced_apply,letters_apply,← hα,special,direction,map_sub,map_one]
  have ht := precision_block (χ) (Multiplicative.ofAdd ∘ b) (w) g hg
    (special_nonzero (graph_ne i s)) (Multiplicative.ofAdd α) (hf.symm ▸ special_dvd _ c)
    (hf.symm ▸ special_pow_dvd _ hc) hv' hl a n
  have h' : IsWeaklyRegular R (cuts e α β g a n ++
      Finset.univ.toList.map (g ∘ δ ∘ η)) := by
    rw [show l = _ from rfl,List.map_cons,List.map_map] at ht
    exact ht
  have h := regular_suffix h'
  rw [List.map_map] at h
  exact h

theorem rows_vanish (z : G) (hz : ∃ c : D, e z = c • e α) : r z = 0 := by
  let Q := Ideal.ofList (cuts e α β g a n)
  have hf : g (fl F)^n ∈ Q := Ideal.subset_span (by simp [cuts])
  have hd : g (δ α) ∈ Q := Ideal.subset_span (by simp [cuts])
  obtain ⟨c,hc⟩ := hz
  obtain ⟨t,_,ht⟩ := line_jet e c hc (F) (dvd_refl _) n
  have H := map_dvd g ht
  rw [map_pow,map_sub,map_mul] at H
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Q.sub_mem_iff_left (Q.mul_mem_left (g t) hd)).mp (Q.mem_of_dvd H hf))

def LocalLine (γ : J → G) : Prop :=
  LineHomology (r ∘ η) (r ∘ γ)

theorem line_homology (γ : J → G) (hg : LineChart p (w) g)
    {c : D} (hc : c ≠ 0) (hα : e α = c • graph i s)
    (hv : LinearIndependent ℤ (transverseMap e i s ∘ b))
    (hγ : ∀ j, ∃ z : D, e (γ j) = z • e α) : LocalLine e α β g a n η γ :=
  block_homology _ _ (line_regular_block e i s α β g a n η hg hc hα hv)
    (fun j => rows_vanish e α β g a n _ (hγ j))

/-- Section 4, at the actual left localization of the full tensor. The
map indexed by none gives β. All other entries are the η's. -/
theorem line_lemma (γ : J → G) {c : D} (hc : c ≠ 0) (hα : e α = c • graph i s)
    (hv : LinearIndependent ℤ (transverseMap e i s ∘ b))
    (hγ : ∀ j, ∃ z : D, e (γ j) = z • e α) :
    LocalLine e α β (R:=AtLine i s) (algebraMap T (AtLine i s)) a n η γ :=
  line_homology e i s α β _ a n η γ (local_chart i s) hc hα hv hγ

end PlaneDiagonal
end
