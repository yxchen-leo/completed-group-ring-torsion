module

public import DiagonalFlat
public import FlatCut

/-!
Normalized group differences on the full tensor. For a line we cut on the
left and interchange the factors. Flatness in the independent projected
directions leaves the inverse character of the distinguished generator
minus one as a regular element on the right.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence Algebra.TensorProduct MvPolynomial
open scoped TensorProduct

variable {S R G I : Type} [CommRing S] [CommRing R] [Group G]
  (k : Type) [CommRing k] [Algebra k S] (χ : G →* S)
local notation "E" => S ⊗[k] S

def ratio (g : G) : E := χ g ⊗ₜ[k] χ g⁻¹ - 1

theorem unit_factor (g : G) : IsUnit ((1:S) ⊗ₜ[k] χ g⁻¹) := by
  refine .of_mul_eq_one ((1:S) ⊗ₜ[k] χ g) ?_
  rw [tmul_mul_tmul,mul_one,← map_mul,inv_mul_cancel,map_one,Algebra.TensorProduct.one_def]

theorem ratio_factor (v : I → G) (i : I) :
    ratio k χ (v i) = -((1:S) ⊗ₜ[k] χ (v i)⁻¹) * rel k (χ ∘ v) (χ ∘ v) i := by
  rw [ratio,rel,Function.comp_apply,neg_mul,mul_sub,neg_sub]
  rw [tmul_mul_tmul,tmul_mul_tmul,one_mul,mul_one,mul_one,← map_mul,inv_mul_cancel,
    map_one,Algebra.TensorProduct.one_def]

variable [IsDomain S] (v : I → G)

theorem regular_ratios (h : (aeval (R:=k) (χ ∘ v)).Flat) {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular E (l.map (ratio k χ ∘ v)) :=
  (of_factors (flat_rel _ _ _ h hl) (fun i _ =>
    ⟨_,(unit_factor k χ (v i)).neg,ratio_factor k χ v i⟩)).1

theorem regular_local (M : Submonoid S) (U : Type) [CommRing U] [Algebra k U] [Algebra S U]
    [IsScalarTower k S U] [IsLocalization M U] (g : E →+* R) (hg : g.Flat)
    (hu : ∀ a ∈ M, IsUnit (g ((1:S) ⊗ₜ[k] a)))
    (hf : (aeval (R:=k) (algebraMap S U ∘ χ ∘ v)).Flat)
    {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular R (l.map (g ∘ ratio k χ ∘ v)) := by
  refine (of_factors (localized k M U g hg hu (χ ∘ v) (χ ∘ v) hf hl) ?_).1
  intro i _
  refine ⟨_,(unit_factor k χ (v i)).neg.map g,?_⟩
  simp only [Function.comp_apply,ratio_factor k χ v i,map_mul]

section
variable (w : S)
local notation "B" => S ⧸ Ideal.span (Singleton.singleton w)
local notation "pr" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton w))

omit [IsDomain S] in
theorem reverse_cut (g : E →+* R) (hg : g.Flat) :
    ∃ f : (S ⊗[k] B) →+* R ⧸ Ideal.span {g (w ⊗ₜ[k] (1:S))},
      f.Flat ∧ ∀ a b, f (a ⊗ₜ[k] pr b) = Ideal.Quotient.mk _ (g (b ⊗ₜ[k] a)) := by
  let c := (Algebra.TensorProduct.comm k S S).toRingHom
  have he (a b : S) : c (a ⊗ₜ[k] b) = b ⊗ₜ[k] a := comm_tmul k a b
  obtain ⟨f,hf,h⟩ := cut k w (g.comp c)
    ((RingHom.Flat.of_bijective (Algebra.TensorProduct.comm k S S).bijective).comp hg)
  simp only [RingHom.comp_apply,he] at f hf h
  exact ⟨f,hf,h⟩

theorem line_regular (α : G) (ha : pr (χ α) = 1) (hne : χ α⁻¹ ≠ 1)
    (M : Submonoid B) (U : Type) [CommRing U] [Algebra k U] [Algebra B U]
    [IsScalarTower k B U] [IsLocalization M U]
    (g : E →+* R) (hg : g.Flat) (hu : ∀ a : S, pr a ∈ M → IsUnit (g (a ⊗ₜ[k] (1:S))))
    (hf : (aeval (R:=k) (algebraMap B U ∘ pr ∘ χ ∘ v)).Flat)
    {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular (R ⧸ Ideal.span {g (w ⊗ₜ[k] (1:S))})
      ((l.map (g ∘ ratio k χ ∘ v) ++ [g (ratio k χ α)]).map (Ideal.Quotient.mk (Ideal.span {g (w ⊗ₜ[k] (1:S))}))) := by
  let q := Ideal.Quotient.mk (Ideal.span {g (w ⊗ₜ[k] (1:S))})
  obtain ⟨f,hf',he⟩ := reverse_cut k w g hg
  have hu' (b : B) (hb : b ∈ M) : IsUnit (f ((1:S) ⊗ₜ[k] b)) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [he]
    exact (hu a hb).map q
  have h := localized_extra k M U f hf' hu' (χ ∘ v) (pr ∘ χ ∘ v) hf hl
    (sub_ne_zero.mpr hne)
  have hr := (cancel_iff _ _).mp h
  have eq1 (a : S) : f (a ⊗ₜ[k] (1:B)) = q (g ((1:S) ⊗ₜ[k] a)) := by
    rw [← map_one pr,he]
  have ha' : q (g (ratio k χ α)) = f ((χ α⁻¹-1) ⊗ₜ[k] (1:B)) := by
    rw [ratio,map_sub,map_sub,map_one,map_one,← he (χ α⁻¹) (χ α),ha,
      TensorProduct.sub_tmul,map_sub,← Algebra.TensorProduct.one_def,map_one]
  have H := of_factors (a := q ∘ g ∘ ratio k χ ∘ v) hr.1 (by
    intro i _
    refine ⟨_,((unit_factor k χ (v i)).map g).map q,?_⟩
    simp only [Function.comp_apply,ratio,rel,map_sub,map_one,he,eq1]
    rw [← map_sub,← map_mul,← map_sub,← map_mul,mul_sub,tmul_mul_tmul,
      tmul_mul_tmul,one_mul,mul_one,mul_one,← map_mul,inv_mul_cancel,map_one,
      ← Algebra.TensorProduct.one_def]
    rw [map_sub,map_sub,map_one,map_one])
  rw [List.map_append,List.map_singleton,List.map_map]
  change IsWeaklyRegular _ (l.map (q ∘ g ∘ ratio k χ ∘ v) ++ [q (g (ratio k χ α))])
  rw [ha',cancel_iff,H.2]
  exact ⟨H.1,hr.2⟩
end

end DiagonalRegular
end
