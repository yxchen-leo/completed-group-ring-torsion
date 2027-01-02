module

public import PositiveKoszul
public import RegularCuts
public import FullPunctured
public import FullCoefficients

/-!
Positive Koszul homology vanishes at every point where the subgroup
characters remain distinct. Work in the actual left localization, use
flatness at the contracted prime on the residue field, and lift regularity
to every prime power.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence Algebra.TensorProduct
open scoped TensorProduct
variable {I G S R : Type} [CommRing S] [IsDomain S] [CommRing R] [Group G]
    (k : Type) [Field k] [Algebra k S]
    (χ : G →* S) (v : I → G) (P : Ideal S) [P.IsPrime]
local notation "E" => S ⊗[k] S

theorem left_regular_block (g : E →+* R) (hg : g.Flat)
    (hu : ∀ x : S, x ∉ P → IsUnit (g (x ⊗ₜ[k] (1:S))))
    (hi : AlgebraicIndependent k (χ ∘ v))
    (hc : Almost k (Ideal.Quotient.mk P ∘ χ ∘ v))
    {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular R (l.map (g ∘ ratio k χ ∘ v)) := by
  let c := Algebra.TensorProduct.comm k S S
  let f := g.comp c.toRingHom
  have hf : f.Flat := (RingHom.Flat.of_bijective c.bijective).comp hg
  have hu' (x) (hx : x ∈ P.primeCompl) : IsUnit (f ((1:S) ⊗ₜ[k] x)) := by
    change IsUnit (g (c _))
    rw [show c ((1:S) ⊗ₜ[k] x) = x ⊗ₜ[k] 1 from comm_tmul k _ _]
    exact hu x hx
  have hr := localized k P.primeCompl (Localization.AtPrime P) f hf hu' (χ ∘ v)
    (χ ∘ v) (prime_flat P _ hi hc) hl
  refine (of_factors hr ?_).1
  intro i _
  refine ⟨_,(unit_factor k χ (v i)).map g,?_⟩
  change g (ratio k χ (v i)) = _ * g (c _)
  unfold rel c
  rw [map_sub,comm_tmul,comm_tmul,← map_mul]
  simp only [Function.comp_apply,ratio,mul_sub,tmul_mul_tmul,one_mul,mul_one]
  rw [← map_mul,inv_mul_cancel,map_one,← Algebra.TensorProduct.one_def]

end DiagonalRegular
end

noncomputable section
namespace PlaneDiagonal
open DiagonalRegular RingBalance RingTheory.Sequence Module KoszulExterior
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {G I R : Type} [AddCommGroup G] [Fintype I] [CommRing R]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (P : Ideal (MvPowerSeries Bool (ZMod p))) [P.IsPrime]
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "T" => Full (PadicInt p)
local notation "fl" => lft D A
local notation "χ" => letters e
local notation "χ₀" => reduced p (letters e)
local notation "δ" => ratio D (letters e)
local notation "v" => Multiplicative.ofAdd ∘ b

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 560000

theorem faithful_regular (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
    (hc : Function.Injective (curveChars e P)) (g : T →+* R) (hg : g.Flat)
    (hu : ∀ x, residue p x ∉ P → IsUnit (g (fl x)))
    {l : List (Bool ⊕ I)} (hl : l.Nodup) (a : ℕ) :
    IsWeaklyRegular R ((p:R)^a :: l.map (g ∘ δ ∘ v)) := by
  obtain ⟨r,hr,ho,hk⟩ := reduce_full (PadicInt.toZMod (p:=p))
    (fun z => ⟨z.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩) p (residue_kernel p)
  obtain ⟨f,hf,hfg⟩ := reduce_flat r ho _ hk g hg
  have hunit (y : S) (hy : y ∉ P) : IsUnit (f (y ⊗ₜ[k] (1:S))) := by
    obtain ⟨x,rfl⟩ := residue_onto p y
    rw [show residue p x ⊗ₜ[k] (1:S) = r (fl x) from (hr.left x).symm,hfg]
    exact (hu _ hy).map _
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  have ht := geometry e b he hb P ⟨false,faithful_axis e b hb P hc false⟩ hc
  have h := left_regular_block k (χ₀) v P f hf hunit (independent_chars e he b) ht hl
  let : Algebra T R := g.toAlgebra
  let : Module.Flat T R := hg
  suffices H : IsWeaklyRegular R (g (p:T) :: l.map (g ∘ δ ∘ v)) by
    rw [map_natCast] at H
    exact (thicken H a).1
  refine reduce_iff.mpr ⟨IsSMulRegular.of_flat («S»:=R) (full_regular (p:=p)),?_⟩
  have hχ (z) : r (δ z) = ratio k (χ₀) z := hr.send_ratio χ z
  simp only [List.map_map,Function.comp_def,← hfg,hχ]
  exact h

def Vanishes (g : T →+* R) (a : ℕ) : Prop :=
  let y := (Ideal.Quotient.mk (Ideal.span {(p:R)^a})).comp g
  let d := SeriesLocal.form (y ∘ δ ∘ v)
  ∀ n, Function.Exact (boundary d (n+1)) (boundary d n)

theorem faithful_vanishes (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
    (hc : Function.Injective (curveChars e P)) (g : T →+* R) (hg : g.Flat)
    (hu : ∀ x, residue p x ∉ P → IsUnit (g (fl x))) (a : ℕ) : Vanishes e b g a := by
  have hl := Finset.univ.nodup_toList (α:=Bool ⊕ I)
  have hr := (reduce_iff.mp (faithful_regular e b P he hb hc g hg hu hl a)).2
  rw [List.map_map] at hr
  let y := (Ideal.Quotient.mk (Ideal.span {(p:R)^a})).comp g
  let z := y ∘ δ ∘ v
  let c := Pi.basisFun (R ⧸ Ideal.span {(p:R)^a}) (Bool ⊕ I)
  exact Rows.acyclic c (SeriesLocal.form z) hl (by simp) (by
    rw [show SeriesLocal.form z ∘ c = z from funext (form_basis z)]
    exact hr)

def puncturedSet := (P.comap (residue p)).primeCompl.map (fl)
abbrev Stalk := Localization (puncturedSet P)

theorem off_line_vanishing (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) (hc : Function.Injective (curveChars e P))
    (a : ℕ) : Vanishes (R:=Stalk P) e b (algebraMap T (Stalk P)) a := by
  refine faithful_vanishes e b P he hb hc _ (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (puncturedSet P))) ?_ a
  intro x hx
  exact IsLocalization.map_units (Stalk P) (⟨_,x,hx,rfl⟩ : puncturedSet P)

end PlaneDiagonal
end
