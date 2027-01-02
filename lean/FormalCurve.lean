module

public import FaithfulCurve
public import LaurentDescent
public import PrimitiveDirections

/-!
The transcendence degree estimate of Section 3 for a rank-at-most-two
p-adic span H in a Laurent field with finite constants. Injectivity
on H and integral independence suffice. No non-Frobenius condition on
a particular generator is needed.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open DiagonalRegular Module
variable {p : ℕ} [hp : Fact p.Prime]
    {K H J : Type} [Field K] [CharP K p] [AddCommGroup H] [Module (PadicInt p) H]
    [Fintype J] (φ : H →+ Additive Kˣ) (hφ : Function.Injective φ)
local notation "D" => PadicInt p

include hφ in
theorem no_scalar_torsion : IsTorsionFree D H := by
  refine isTorsionFree_iff_smul_eq_zero.mpr ?_
  intro s v hv
  by_cases hs : s = 0
  · exact Or.inl hs
  obtain ⟨t,ht⟩ := PlaneDiagonal.divides_prime_power hs
  have hh : (p^s.valuation) • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow,← ht,mul_smul,hv,smul_zero]
  apply Or.inr
  apply hφ
  rw [map_zero]
  exact no_torsion p _ _ (by rw [← map_nsmul,hh,map_zero])

theorem plane_retract [Free D H] [Module.Finite D H] (h : finrank D H ≤ 2) :
    ∃ (u : H →ₗ[D] D × D) (v : D × D →ₗ[D] H), v.comp u = LinearMap.id := by
  let b := finBasis D H
  let t := (Basis.singleton Unit D).prod (Basis.singleton Unit D)
  obtain ⟨j⟩ : Nonempty (Fin (finrank D H) ↪ (Unit ⊕ Unit)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨b.constr D (t ∘ j),t.constr D (Function.extend j b 0),b.ext ?_⟩
  intro i
  rw [LinearMap.comp_apply,Basis.constr_basis,Function.comp_apply,Basis.constr_basis,
    j.injective.extend_apply]
  rfl

include hφ in
theorem rank_two_estimate [Module.Finite D H] [Algebra (ZMod p) K]
    (h : finrank D H ≤ 2) (x : J → H) (hx : LinearIndependent ℤ x)
    (hc : ∀ z : K, (∀ m : ℕ, ∃ y, y ^ (p^m) = z) → IsAlgebraic (ZMod p) z) :
    Almost (ZMod p) (value ∘ φ ∘ x) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => exact .inl (algebraicIndependent_empty_type)
  | inr hj =>
    let := no_scalar_torsion (p:=p) φ hφ
    let : Free D H := free_of_finite_type_torsion_free'
    obtain ⟨u,v,hu⟩ := plane_retract h
    let f := Fintype.linearCombination ℤ x
    let c := (Units.coeHom K).comp
      (AddMonoidHom.toMultiplicative (φ.comp f.toAddMonoidHom))
    let χ := fun z => value (φ (v z))
    let e := (u.restrictScalars ℤ).comp f
    have hi : Function.Injective c := by
      intro y z hy
      have he : φ (f y.toAdd) = φ (f z.toAdd) := value_injective hy
      apply Multiplicative.toAdd.injective
      exact funext (Fintype.linearIndependent_iffₛ.mp hx _ _ (hφ he))
    have hl : ∀ g, c (Multiplicative.ofAdd g) = χ (e g) := by
      intro g
      change value (φ (f g)) = value (φ (v (u (f g))))
      rw [← LinearMap.comp_apply,hu,LinearMap.id_apply]
    have hb := curve_bound e χ c hi
      (fun y n => by rw [show χ (n • y) = value (φ (v (n • y))) from rfl,
        map_nsmul,map_nsmul,value_nsmul]) hl hc (Pi.basisFun ℤ J)
    have he : c ∘ Multiplicative.ofAdd ∘ Pi.basisFun ℤ J = value ∘ φ ∘ x := by
      funext i
      change value (φ (Fintype.linearCombination ℤ x (Pi.basisFun ℤ J i))) = value (φ (x i))
      rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
    exact he ▸ hb

end CurveDescent
end

noncomputable section
namespace CurveDescent
open DiagonalRegular IntermediateField
variable {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J]

theorem trdeg_bound {x : J → K} (h : Almost k x) :
    ↑(Fintype.card J - 1) ≤ Algebra.trdeg k (adjoin k (Set.range x)) := by
  classical
  let F := adjoin k (Set.range x)
  let y : J → F := fun j => ⟨x j,subset_adjoin k _ (Set.mem_range_self j)⟩
  have he : F.val ∘ y = x := rfl
  rw [← he,almost_map F.val F.val.injective] at h
  rcases h with hi | ⟨j,hi⟩
  · refine le_trans ?_ hi.cardinalMk_le_trdeg
    simp
  refine le_trans ?_ hi.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype,Fintype.card_subtype_compl (fun i => i = j)]
  simp

end CurveDescent
end

noncomputable section
namespace CurveDescent
open Module IntermediateField
attribute [local instance] CurveFields.laurentChar
variable {p : ℕ} [hp : Fact p.Prime] {k H J : Type}
    [Field k] [CharP k p] [Finite k] [Algebra (ZMod p) (HahnSeries ℤ k)]
    [AddCommGroup H] [Module (PadicInt p) H] [Module.Finite (PadicInt p) H]
    [Fintype J]
local notation "K" => HahnSeries ℤ k

theorem laurent_core (z : K) (hz : ∀ m : ℕ, ∃ y, y ^ (p^m) = z) :
    IsAlgebraic (ZMod p) z := by
  obtain ⟨c,rfl⟩ := (CurveFields.intersection p z).mp
    (fun m => (CurveFields.mem p z m).mpr (hz m))
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  let i : k →ₐ[ZMod p] K :=
    { HahnSeries.C with
      commutes' := DFunLike.congr_fun (RingHom.ext_zmod
        ((HahnSeries.C (Γ:=ℤ)).comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) K)) }
  let := Module.Finite.of_finite (R:=ZMod p) (M:=k)
  exact (IsAlgebraic.of_finite (ZMod p) c).algHom i

theorem formal_curve (φ : H →+ Additive Kˣ) (hφ : Function.Injective φ)
    (h : finrank (PadicInt p) H ≤ 2) (x : J → H) (hx : LinearIndependent ℤ x) :
    ↑(Fintype.card J - 1) ≤
      Algebra.trdeg (ZMod p) (adjoin (ZMod p) (Set.range (value ∘ φ ∘ x))) :=
  trdeg_bound (rank_two_estimate φ hφ h x hx laurent_core)

end CurveDescent
end
