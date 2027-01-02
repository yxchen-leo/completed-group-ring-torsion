module

public import CosetBasis
public import ReducedBasis
public import PairElimination

/-!
Elimination for every independent pair, integrally and at each
finite precision, before and after any flat base change. The target
is the quotient by the two balancing equations.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries DiagonalRegular SeriesLocal RingTheory.Sequence

variable {R G I : Type} [CommRing R] [Group G] (χ : G →* MvPowerSeries Bool R)
  (b : Bool ⊕ I → G)
local notation "S" => MvPowerSeries Bool R
local notation "a" => ratio R χ ∘ b

theorem flat_pair_regular (v : Bool → S) (hf : (MvPolynomial.aeval (R:=R) v).Flat)
    (hv : ∀ i, χ (b (.inl i)) - 1 = v i) :
    IsWeaklyRegular (Full R) [a (.inl false),a (.inl true)] := by
  have hr := all_rel R v v hf (l:=[false,true]) (by simp)
  refine (of_factors («a»:=fun i => a (.inl i)) hr ?_).1
  intro i _
  refine ⟨_,(unit_factor R χ (b (.inl i))).neg,?_⟩
  rw [Function.comp_apply,ratio_factor R χ b]
  simp only [DiagonalRegular.rel,Function.comp_apply,← hv,TensorProduct.tmul_sub,
    TensorProduct.sub_tmul,sub_sub_sub_cancel_right]

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries DiagonalRegular SeriesLocal RingTheory.Sequence PlaneAlgebra

variable {p : ℕ} [Fact p.Prime] {I : Type}
  (b : Bool ⊕ I → PadicInt p × PadicInt p)
  (h : area (b (.inl false)) (b (.inl true)) ≠ 0)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "v" => (Multiplicative.ofAdd ∘ b)
local notation "ρ" a => PadicInt.toZModPow (p:=p) a
local notation "χ" a => MonoidHom.comp (RingHom.toMonoidHom
  (MvPowerSeries.map (σ:=Bool) (PadicInt.toZModPow (p:=p) a))) (charHom p)

include h

theorem regular_integral_pair :
    IsWeaklyRegular (Full D) [(ratio D (charHom p) ∘ v) (.inl false),
      (ratio D (charHom p) ∘ v) (.inl true)] := by
  obtain ⟨J,_,w,f,hf,he⟩ := pair_expansion h
  exact flat_pair_regular _ _ _ (flat_substitution hf _ he) (fun i => by cases i <;> rfl)

theorem regular_finite_pair (a : ℕ) :
    IsWeaklyRegular (Full (ZMod (p^a))) [(ratio (ZMod (p^a)) (χ a) ∘ v) (.inl false),
      (ratio (ZMod (p^a)) (χ a) ∘ v) (.inl true)] := by
  obtain ⟨J,_,w,f,hf,he⟩ := pair_expansion h
  obtain ⟨g,hg,hq⟩ := reduced_basis (ρ a) (onto_power p a) (p^a)
    (by rw [Nat.cast_pow,precision_kernel]) f w hf
  refine flat_pair_regular _ _ _ (flat_substitution hg (fun i => g (X i)) (fun _ => rfl)) ?_
  intro i
  rw [← map_X (ρ a),hq,he,direction,map_sub,map_one]
  cases i <;> rfl

variable [Fintype I] {T : Type} [CommRing T]

theorem eliminate_integral (q : Full D →+* T) (hq : q.Flat) :
    let d := q ∘ (ratio D (charHom p) ∘ v)
    Axes.Quasi (Ideal.Quotient.mk (Axes.balanced d)) d :=
  Axes.flat_quasi _ _ hq (regular_integral_pair b h)

theorem eliminate_finite (a : ℕ) (q : Full (ZMod (p^a)) →+* T) (hq : q.Flat) :
    let d := q ∘ (ratio (ZMod (p^a)) (χ a) ∘ v)
    Axes.Quasi (Ideal.Quotient.mk (Axes.balanced d)) d :=
  Axes.flat_quasi _ _ hq (regular_finite_pair b h a)

end PlaneDiagonal
end
