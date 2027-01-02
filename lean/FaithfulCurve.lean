module

public import IndependentLogs
public import CurveRank
public import KernelTruncation

/-!
Curves with faithful character group. The truncated relations produce
fixed independent logarithmic forms at every Frobenius level. Descent
recovers at least n−1 algebraically independent generators.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open Module DiagonalRegular

variable {p : ℕ} [hp : Fact p.Prime] {F K : Type} [Field F] [Field K] [CharP F p] [CharP K p]
  {G : Type} [AddCommGroup G] {J : Type} [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (χ : PadicInt p × PadicInt p → K)
  (f : F →+* K) (φ : G →ₗ[ℤ] Additive Fˣ)
local notation "D" => PadicInt p

omit [CharP F p] in
theorem truncation_form
    (hχ : ∀ (y : D × D) (n : ℕ), χ (n • y) = χ y ^ n)
    (he : ∀ g, f (value (φ g)) = χ (e g))
    (C : Type) [Field C] [CharP C p] [Algebra C F]
    (z : J → Additive Fˣ) (u : ℕ) (g : J → G) (hg : ∀ j, φ (g j) = (p^u) • z j)
    (a : J → D) (ha : ∑ j, a j • e (g j) = 0)
    (ρ : D →+* C) (m : ℕ) :
    ∃ y : F, y ∈ tier p f m ∧ form p C y = ∑ j, ρ (a j) • logMap p C F (z j) := by
  obtain ⟨b,hb,y,hy⟩ := truncation ρ a (fun j => e (g j)) ha (m+1+u) (by omega)
  let t := ∑ j, b j • z j
  refine ⟨value t,(mem_tier p f _ _).mpr ⟨χ y ^ p,?_⟩,?_⟩
  · have hx : φ (∑ j, b j • g j) = (p^u) • t := by
      simp only [map_sum,map_nsmul,hg,t]
      refine Eq.trans ?_ (Finset.sum_nsmul Finset.univ (p^u) (fun j => b j • z j))
      exact Finset.sum_congr rfl fun j _ => smul_comm (b j) (p^u) (z j)
    have h := he (∑ j, b j • g j)
    rw [hx,value_nsmul,map_pow,map_sum] at h
    simp only [map_nsmul] at h
    rw [hy,hχ] at h
    apply iterateFrobenius_inj K p u
    rw [iterateFrobenius_def,iterateFrobenius_def,h,← pow_mul,← pow_mul,
      ← mul_assoc,← pow_succ',← pow_add]
  change logMap p C F t = _
  simp only [t,map_sum,map_nsmul,← hb,Nat.cast_smul_eq_nsmul]

variable [Algebra (ZMod p) F] [Algebra (ZMod p) K]

theorem curve_in_subfield [Nonempty J] [Algebra.EssFiniteType (ZMod p) F]
    (hχ : ∀ (y : D × D) (n : ℕ), χ (n • y) = χ y ^ n)
    (he : ∀ g, f (value (φ g)) = χ (e g)) (hφ : Function.Injective φ)
    (b : Basis J ℤ G)
    (ht : IntermediateField.adjoin (ZMod p) (Set.range (value ∘ φ ∘ b)) = ⊤)
    (core : ∀ x : K, (∀ m : ℕ, ∃ y, y ^ (p^m) = x) → IsAlgebraic (ZMod p) x) :
    Almost (ZMod p) (value ∘ φ ∘ b) := by
  let _ := Free.of_basis b
  let _ := Module.Finite.of_basis b
  obtain ⟨h₁,h₂⟩ := saturation_free p φ hφ
  let C := fixedField p f
  let _ := perfect_core p f core
  let z := finBasis ℤ (saturate p φ)
  have hn := saturation_size p φ hφ b z
  obtain ⟨u,g,hg⟩ := common_power p φ z
  obtain ⟨I,_,a,w,hi,ha,hw⟩ := plane_matrix (fun j => e (g j))
  let ρ := (ZMod.castHom (dvd_refl p) C).comp (PadicInt.toZMod (p := p))
  have hv := reduce_rows ρ a w hw _ (logs_independent p C φ z)
  obtain ⟨j⟩ := ‹Nonempty J›
  have hx := (isAlgebraic_ringHom_iff_of_comp_eq (RingEquiv.refl (ZMod p)) f
    f.injective (RingHom.ext_zmod _ _) (a := value (φ (b j)))).not.mpr
      (infinite_order p φ hφ _ (b.ne_zero j))
  obtain ⟨q,hq⟩ := recover p f core _ hx _ hv
    (fun m i => truncation_form e χ f φ hχ he C (fun j => (z j).val) u g hg (a i) (ha i) ρ m)
  exact almost_of_size _ ht q hq (by rw [Fintype.card_option]; omega)

open IntermediateField

omit [CharP K p] [Fintype J] in
theorem lift_units (χ : Multiplicative G →* K) (b : Basis J ℤ G)
    (T : IntermediateField (ZMod p) K)
    (ht : ∀ j, χ (Multiplicative.ofAdd (b j)) ∈ T) :
    ∃ u : G →ₗ[ℤ] Additive Tˣ, ∀ x, T.val (value (u x)) = χ (Multiplicative.ofAdd x) := by
  have he (x : G) : χ (Multiplicative.ofAdd x) ∈ T := by
    have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem g h => obtain ⟨i,rfl⟩ := h; exact ht i
    | zero => rw [ofAdd_zero,map_one]; exact T.one_mem
    | add x y _ _ hx hy => rw [ofAdd_add,map_mul]; exact T.mul_mem hx hy
    | smul a x _ hx => rw [ofAdd_zsmul,map_zpow]; exact T.toSubfield.zpow_mem hx _
  let d : Multiplicative G →* T :=
    { toFun := fun x => ⟨χ x,he x.toAdd⟩
      map_one' := Subtype.ext χ.map_one
      map_mul' := fun x y => Subtype.ext (χ.map_mul x y) }
  let u : G →+ Additive Tˣ :=
    { toFun := fun g => Additive.ofMul (d.toHomUnits (Multiplicative.ofAdd g))
      map_zero' := by rw [ofAdd_zero,map_one]; rfl
      map_add' := fun x y => by rw [ofAdd_add,map_mul]; rfl }
  exact ⟨u.toIntLinearMap,fun _ => rfl⟩

omit [Fintype J] in
theorem almost_map {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (i : R →ₐ[k] S) (hi : Function.Injective i) (x : J → R) :
    Almost k (i ∘ x) ↔ Almost k x := by
  constructor
  · rintro (h|⟨j,h⟩)
    · exact .inl (AlgebraicIndependent.of_comp i h)
    exact .inr ⟨j,AlgebraicIndependent.of_comp i h⟩
  rintro (h|⟨j,h⟩)
  · exact .inl (h.map' hi)
  exact .inr ⟨j,h.map' hi⟩

theorem curve_bound [Nonempty J] (c : Multiplicative G →* K) (h : Function.Injective c)
    (hχ : ∀ (y : D × D) (n : ℕ), χ (n • y) = χ y ^ n)
    (he : ∀ g, c (Multiplicative.ofAdd g) = χ (e g))
    (core : ∀ x : K, (∀ m : ℕ, ∃ y, y ^ (p^m) = x) → IsAlgebraic (ZMod p) x)
    (b : Basis J ℤ G) : Almost (ZMod p) (c ∘ Multiplicative.ofAdd ∘ b) := by
  let x := c ∘ Multiplicative.ofAdd ∘ b
  let T := adjoin (ZMod p) (Set.range x)
  obtain ⟨u,hu⟩ := lift_units (p := p) c b T
    (fun j => subset_adjoin _ _ (Set.mem_range_self (f := x) j))
  have hx : T.val ∘ (value ∘ u ∘ b) = x := funext fun j => hu (b j)
  have ht : adjoin (ZMod p) (Set.range (value ∘ u ∘ b)) = ⊤ := by
    apply IntermediateField.map_injective T.val
    rw [adjoin_map,← Set.range_comp,hx]
    change T = _
    ext t
    exact ⟨fun h => ⟨⟨t,h⟩,trivial,rfl⟩,fun ⟨z,_,hz⟩ => hz ▸ z.property⟩
  let _ : Algebra.EssFiniteType (ZMod p) T :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range x))
  have hi : Function.Injective u := by
    intro a b hab
    exact Multiplicative.ofAdd.injective (h ((hu a).symm.trans
      ((congrArg (T.val ∘ value) hab).trans (hu b))))
  change Almost (ZMod p) x
  rw [← hx,almost_map _ T.val.injective]
  exact curve_in_subfield e χ T.val.toRingHom u hχ
    (fun g => (hu g).trans (he g)) hi b ht core

end CurveDescent
end
