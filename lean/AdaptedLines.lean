module

public import LocalLine
public import LineGeometry

/-!
The hypotheses on the adapted rows hold on every lattice line that meets
the subgroup nontrivially. Pick a generator of least valuation on the line
and a generator with unit transverse component. The same basis works at
all precisions and thicknesses.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module

variable {p : ℕ} [hp : Fact p.Prime] {G I J : Type} [AddCommGroup G]
    (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (i : Bool) (s : PadicInt p)
local notation "D" => PadicInt p
local notation "τ" => transverseMap e i s

theorem transverse_unit (hd : DenseRange e) (b : Basis (I ⊕ J) ℤ G)
    (hz : ∀ j, τ (b (.inr j)) = 0) : ∃ j, IsUnit (τ (b (.inl j))) := by
  by_contra! he
  let C := IsLocalRing.maximalIdeal D
  have hz' : slope i s (coordAxis p (!i)) ∈ C := by
    refine hd.induction_on (p:=fun z => slope i s z ∈ C) _ ?_ ?_
    · refine (closed_nonunits p).preimage ?_
      cases i <;> simp only [slope,component] <;> fun_prop
    intro x
    change τ x ∈ C
    have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq];trivial
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j,rfl⟩ := h
      cases j with
      | inl j => exact he j
      | inr j => rw [hz];exact C.zero_mem
    | zero => rw [map_zero]; exact C.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
    | smul n x _ hx => rw [map_smul];exact C.smul_of_tower_mem n hx
  cases i <;> simp [slope,component,coordAxis,C] at hz'

def Adapted (b : Basis (Option I ⊕ Option J) ℤ G) : Prop :=
  LinearIndependent ℤ (τ ∘ b ∘ Sum.inl) ∧ IsUnit (τ (b (.inl none))) ∧
  (∃ c : D, c ≠ 0 ∧ e (b (.inr none)) = c • graph i s) ∧
    ∀ j, ∃ z : D, e (b (.inr (some j))) = z • e (b (.inr none))

theorem adapted_basis [Free ℤ G] [Module.Finite ℤ G] (he : Function.Injective e) (hd : DenseRange e)
    {x : G} (hx : x ≠ 0) (h : τ x = 0) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (b : Basis (Option U ⊕ Option V) ℤ G),
      Adapted e i s b := by
  classical
  obtain ⟨L,K,_,_,c,hl,_,hc⟩ := separated_basis (τ) hx h
  obtain ⟨V,_,b,hb,hk,j,hj,hm⟩ :=
    distinguish (τ) c hl hc (fun l => (component p i (e (c (.inr l)))).valuation)
  obtain ⟨q,hq⟩ := transverse_unit e i s hd b hk
  let U := {z : L // z ≠ q}
  let f : Option U ≃ L := Equiv.optionSubtypeNe q
  let φ := Equiv.sumCongr f (Equiv.refl (Option V))
  let b' := b.reindex φ.symm
  have hl' (l : Option U) : b' (.inl l) = b (.inl (f l)) := b.reindex_apply _ _
  have hr' (l : Option V) : b' (.inr l) = b (.inr l) := b.reindex_apply _ _
  have hne := b.ne_zero (.inr none)
  refine ⟨U,V,inferInstance,inferInstance,b',?_,?_,?_,?_⟩
  · rw [show b' ∘ Sum.inl = b ∘ Sum.inl ∘ f from funext hl']
    exact hb.comp f f.injective
  · rw [hl']
    exact hq
  · rw [hr']
    exact ⟨_,transverse_scalar e he hne (hk none),(transverse_zero e).mp (hk none)⟩
  intro l
  obtain ⟨u,hu,hv⟩ := hm (some l)
  rw [hr',hr']
  exact normalized e he hne (hk none) (hk _) (by rw [hj,hu];exact hv)

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module
variable {p : ℕ} [hp : Fact p.Prime] {G I J : Type} [AddCommGroup G]
    (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (i : Bool) (s : PadicInt p)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "τ" => transverseMap e i s

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

def AllCuts [Fintype I] [Fintype J] (b : Basis (Option I ⊕ Option J) ℤ G) : Prop :=
  ∀ a n, LocalLine e (b (.inr none)) (b (.inl none)) (R:=AtLine i s)
    (algebraMap T (AtLine i s)) a n (b ∘ Sum.inl ∘ some) (b ∘ Sum.inr ∘ some)

theorem adapted_cuts [Fintype I] [Fintype J] (b : Basis (Option I ⊕ Option J) ℤ G)
    (hb : Adapted e i s b) : AllCuts e i s b := by
  obtain ⟨hi,_,⟨c,hc,he⟩,hh⟩ := hb
  intro a n
  refine line_lemma e i s _ _ _ _ _ _ hc he ?_ hh
  have eq : (fun j : Option I => Option.elim j (b (.inl none)) (b ∘ Sum.inl ∘ some)) =
      b ∘ Sum.inl := by funext j;cases j <;> rfl
  rw [eq]
  exact hi

theorem every_line [Free ℤ G] [Module.Finite ℤ G] (he : Function.Injective e) (hd : DenseRange e)
    {x : G} (hx : x ≠ 0) (h : τ x = 0) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (b : Basis (Option U ⊕ Option V) ℤ G),
      Adapted e i s b ∧ AllCuts e i s b := by
  obtain ⟨U,V,_,_,b,hb⟩ := adapted_basis e i s he hd hx h
  exact ⟨U,V,inferInstance,inferInstance,b,hb,adapted_cuts e i s b hb⟩

end PlaneDiagonal
end
