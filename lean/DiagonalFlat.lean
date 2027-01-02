module

public import PolynomialRegular
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Regular.Flat

/-!
Flat base change of polynomial differences, also when the required
flatness on the second factor only holds after inverting denominators.
The other factor may contribute one further regular constant.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence MvPolynomial
open scoped TensorProduct

variable {R S T I : Type} [CommRing R] [CommRing S] [CommRing T]

theorem transfer (g : R →+* S) (hg : g.Flat) {l : List R}
    (h : IsWeaklyRegular R l) : IsWeaklyRegular S (l.map g) := by
  let := g.toAlgebra
  have h' : Module.Flat R S := hg
  exact h.of_flat (S:=S)

variable (k : Type) [CommRing k] [Algebra k T] [Algebra k S]

local notation "E" => T ⊗[k] S

def poly (T : Type) [CommRing T] [Algebra k T] (v : I → S) :
    MvPolynomial I T →ₐ[T] T ⊗[k] S :=
  (Algebra.TensorProduct.lTensor (S:=T) T (aeval (R:=k) v)).comp
    (algebraTensorAlgEquiv k T).symm.toAlgHom

theorem poly_X (v : I → S) (i : I) :
    poly k T v (X i) = (1 : T) ⊗ₜ[k] v i := by
  rw [poly,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,algebraTensorAlgEquiv_symm_X]
  change (1 : T) ⊗ₜ[k] (aeval (R:=k) v) (X i) = _
  rw [aeval_X]

theorem poly_C (v : I → S) (a : T) :
    poly k T v (C a) = a ⊗ₜ[k] (1 : S) :=
  (poly k T v).commutes a

theorem poly_flat (v : I → S) (hf : (aeval (R:=k) v).Flat) : (poly k T v).Flat :=
  RingHom.Flat.comp (RingHom.Flat.of_bijective (algebraTensorAlgEquiv k T).symm.bijective)
    (RingHom.Flat.lTensor (S:=T) T hf)

def rel (u : I → T) (v : I → S) (i : I) : E :=
  (1 : T) ⊗ₜ[k] v i - u i ⊗ₜ[k] (1:S)

theorem rel_map (u : I → T) (v : I → S) (l : List I) :
    (l.map (delta u)).map (poly k T v) = l.map (rel k u v) := by
  simp only [List.map_map,Function.comp_def,delta,map_sub,poly_X,poly_C]
  rfl

variable [IsDomain T]

theorem flat_rel (u : I → T) (v : I → S) (hf : (aeval (R:=k) v).Flat)
    {l : List I} (hl : l.Nodup) : IsWeaklyRegular E (l.map (rel k u v)) := by
  rw [← rel_map]
  exact transfer _ (poly_flat k v hf) (regular_deltas u hl)

theorem flat_extra (u : I → T) (v : I → S) (hf : (aeval (R:=k) v).Flat)
    {l : List I} (hl : l.Nodup) {t : T} (ht : t ≠ 0) :
    IsWeaklyRegular E (l.map (rel k u v) ++ [t ⊗ₜ[k] (1:S)]) := by
  rw [← rel_map,← poly_C k v t,← List.map_singleton,← List.map_append]
  exact transfer _ (poly_flat k v hf) (regular_extra u hl ht)

section Localize

omit [IsDomain T] in
theorem base_factor (M : Submonoid S) {U : Type} [CommRing U] [Algebra k U] [Algebra S U]
    [IsScalarTower k S U] [IsLocalization M U] (g : E →+* R) (hg : g.Flat)
    (hu : ∀ a ∈ M, IsUnit (g ((1:T) ⊗ₜ[k] a))) :
    ∃ q : T ⊗[k] U →+* R, q.Flat ∧
      ∀ t s, q (t ⊗ₜ[k] algebraMap S U s) = g (t ⊗ₜ[k] s) := by
  let l := Algebra.TensorProduct.lTensor (S:=T) T (IsScalarTower.toAlgHom k S U)
  let B := T ⊗[k] U
  let : Algebra E B := l.toRingHom.toAlgebra
  have ht : IsScalarTower T E B := IsScalarTower.of_algebraMap_eq fun t => (l.commutes t).symm
  let W := M.map (Algebra.TensorProduct.includeRight (R:=k) (A:=T))
  have hl : IsLocalization W B :=
    IsLocalization.tensorProduct_tensorProduct_right k T M U (by ext a; rfl)
  have he (a : W) : IsUnit (g a) := by
    obtain ⟨s,hs,ha⟩ := a.property
    rw [← ha]
    exact hu s hs
  let q := IsLocalization.lift (S:=B) he
  have hq (a : E) : q (algebraMap E B a) = g a := IsLocalization.lift_eq he _
  refine ⟨q,?_,fun t s => hq (t ⊗ₜ[k] s)⟩
  let : Algebra E R := g.toAlgebra
  let : Algebra B R := q.toAlgebra
  have htr : IsScalarTower E B R := IsScalarTower.of_algebraMap_eq fun a => (hq a).symm
  exact (Module.flat_iff_of_isLocalization B W R).mpr hg

variable (M : Submonoid S) (U : Type) [CommRing U] [Algebra k U] [Algebra S U]
  [IsScalarTower k S U] [IsLocalization M U] (g : T ⊗[k] S →+* R)

theorem localized (hg : g.Flat) (hu : ∀ a ∈ M, IsUnit (g ((1:T) ⊗ₜ[k] a)))
    (u : I → T) (v : I → S)
    (hf : (aeval (R:=k) (algebraMap S U ∘ v)).Flat)
    {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular R (l.map (g ∘ rel k u v)) := by
  obtain ⟨q,hq,he⟩ := base_factor k M (U:=U) g hg hu
  have h := transfer _ hq (flat_rel k u _ hf hl)
  rw [List.map_map] at h
  convert h using 2
  funext i
  simp only [Function.comp_apply,rel,map_sub,he]
  rw [← map_one (algebraMap S U),he]

theorem localized_extra (hg : g.Flat) (hu : ∀ a ∈ M, IsUnit (g ((1:T) ⊗ₜ[k] a)))
    (u : I → T) (v : I → S)
    (hf : (aeval (R:=k) (algebraMap S U ∘ v)).Flat)
    {l : List I} (hl : l.Nodup) {t : T} (ht : t ≠ 0) :
    IsWeaklyRegular R (l.map (g ∘ rel k u v) ++ [g (t ⊗ₜ[k] (1:S))]) := by
  obtain ⟨q,hq,he⟩ := base_factor k M (U:=U) g hg hu
  have h := transfer _ hq (flat_extra k u _ hf hl ht)
  have e : g ∘ rel k u v = q ∘ rel k u (algebraMap S U ∘ v) := by
    funext i
    simp only [Function.comp_apply,rel,map_sub,he]
    rw [← map_one (algebraMap S U),he]
  rw [List.map_append,List.map_singleton,List.map_map,← e,
    ← map_one (algebraMap S U),he] at h
  exact h

end Localize
end DiagonalRegular
end
