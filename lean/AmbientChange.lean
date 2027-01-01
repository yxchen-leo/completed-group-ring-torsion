module

public import Survival

/-!
# Changing ambient groups along compact embeddings
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open CompletedMaps Survival
attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

variable {R G H W : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group W] [TopologicalSpace W] {n : ℕ}

abbrev withinGroup [IsTopologicalGroup G] (Γ : Subgroup G) :=
  Γ.subgroupOf Γ.topologicalClosure

theorem dense_within [IsTopologicalGroup G] (Γ : Subgroup G) :
    Dense (withinGroup Γ : Set Γ.topologicalClosure) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have he : Subtype.val '' (withinGroup Γ : Set Γ.topologicalClosure) = (Γ : Set G) :=
    congrArg SetLike.coe (Subgroup.map_subgroupOf_eq_of_le Γ.le_topologicalClosure)
  exact (show x.val ∈ closure (Subtype.val '' (withinGroup Γ : Set Γ.topologicalClosure))
    from he.symm ▸ (show x.val ∈ closure (Γ : Set G) from x.property))

theorem compact_closure [IsTopologicalGroup G] [CompactSpace G] (Γ : Subgroup G) :
    CompactSpace Γ.topologicalClosure :=
  isCompact_iff_compactSpace.mp Γ.isClosed_topologicalClosure.isCompact

theorem copies_retract {Γ : Subgroup G} {Δ : Subgroup H}
    (φ : G →* H) (hφ : Continuous φ) (i : ∀ g ∈ Γ, φ g ∈ Δ)
    (ψ : H →* G) (hψ : Continuous ψ) (j : ∀ g ∈ Δ, ψ g ∈ Γ)
    (hi : Function.LeftInverse ψ φ) (h : Copies (T R Γ) n) : Copies (T R Δ) n :=
  let ⟨f,_,hf⟩ := summand_of_retraction Γ R Δ φ hφ i ψ hψ j hi
  h.map f.toAddMonoidHom hf.injective

theorem dense_image [CompactSpace G] [T2Space W] (Γ : Subgroup G) (hd : Dense (Γ : Set G))
    (f : G →* W) (hf : Continuous f) (hi : Function.Injective f) :
    closure (Γ.map f : Set W) = (f.range : Set W) := by
  rw [Subgroup.coe_map,(hf.isClosedEmbedding hi).closure_image_eq,hd.closure_eq,
    Set.image_univ,MonoidHom.coe_range]

omit [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace W] in
theorem range_match (f : G →* W) (g : H →* W) (hi : Function.Injective f)
    (hj : Function.Injective g) (h : f.range = g.range) :
    ∃ e : G ≃* H, ∀ x : G, g (e x) = f x := by
  let u := MonoidHom.ofInjective hi
  let v := MonoidHom.ofInjective hj
  let w := MulEquiv.subgroupCongr h
  refine ⟨u.trans (w.trans v.symm),fun x => ?_⟩
  exact congrArg Subtype.val (v.apply_symm_apply (w (u x)))

theorem compact_change [CompactSpace G] [CompactSpace H] [T2Space W]
    (Γ : Subgroup G) (Δ : Subgroup H) (hΓ : Dense (Γ : Set G)) (hΔ : Dense (Δ : Set H))
    (f : G →* W) (hf : Continuous f) (hi : Function.Injective f)
    (g : H →* W) (hg : Continuous g) (hj : Function.Injective g) (hh : Γ.map f = Δ.map g)
    (h : Copies (T R Γ) n) : Copies (T R Δ) n := by
  have hr : f.range = g.range := SetLike.coe_injective
    ((dense_image Γ hΓ f hf hi).symm.trans
      ((congrArg (fun K : Subgroup W => closure (K : Set W)) hh).trans
        (dense_image Δ hΔ g hg hj)))
  obtain ⟨e,he⟩ := range_match f g hi hj hr
  have he' (y : H) : f (e.symm y) = g y :=
    (he (e.symm y)).symm.trans (congrArg g (e.apply_symm_apply _))
  have ce : Continuous e := (hg.isClosedEmbedding hj).isInducing.continuous_iff.mpr
    ((show g ∘ e = f from funext he).symm ▸ hf)
  have ce' : Continuous e.symm := (hf.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    ((show f ∘ e.symm = g from funext he').symm ▸ hg)
  have eΓ (x : G) (hx : x ∈ Γ) : e x ∈ Δ :=
    let ⟨y,hy,ey⟩ := Subgroup.mem_map.mp (show f x ∈ Δ.map g from
      hh ▸ Subgroup.mem_map_of_mem f hx)
    hj (ey.trans (he x).symm) ▸ hy
  have eΔ (y : H) (hy : y ∈ Δ) : e.symm y ∈ Γ :=
    let ⟨x,hx,ex⟩ := Subgroup.mem_map.mp (show g y ∈ Γ.map f from
      hh.symm ▸ Subgroup.mem_map_of_mem g hy)
    hi (ex.trans (he' y).symm) ▸ hx
  exact copies_retract e.toMonoidHom ce eΓ e.symm.toMonoidHom ce' eΔ e.left_inv h

theorem descend_order {p a c : ℕ} [Fact p.Prime] {A : Type} [CommGroup A]
    [TopologicalSpace A] [CompactSpace A] [IsTopologicalGroup A]
    (Δ Λ : Subgroup A) (hl : Λ ≤ Δ) (ha : 0 < a) (hindex : Λ.relIndex Δ ∣ p^c)
    (h : Copies (T R (withinGroup Δ)) (p^(a+c))) :
    Copies (T R (withinGroup (Λ.subgroupOf Δ.topologicalClosure))) (p^a) := by
  let := compact_closure Δ
  let J := Λ.subgroupOf Δ.topologicalClosure
  let K := J.subgroupOf (withinGroup Δ)
  have hK : K.index ∣ p^c :=
    dvd_trans (dvd_of_eq (Subgroup.relIndex_subgroupOf Δ.le_topologicalClosure)) hindex
  let : K.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hK⟩
  have h₁ := survive_subgroup (withinGroup Δ) K (dense_within Δ) ha hK h
  exact Eq.mp (congrArg (fun B : Subgroup Δ.topologicalClosure =>
    Copies (T R (withinGroup B)) (p^a))
    (Subgroup.map_subgroupOf_eq_of_le (Subgroup.subgroupOf_mono Δ.topologicalClosure hl))) h₁

theorem closed_change [IsTopologicalGroup G] [CompactSpace G]
    [CompactSpace H] [T2Space W] (Γ : Subgroup G) (Δ : Subgroup H) (hΔ : Dense (Δ : Set H))
    (f : G →* W) (hf : Continuous f) (hi : Function.Injective f)
    (g : H →* W) (hg : Continuous g) (hj : Function.Injective g) (hh : Γ.map f = Δ.map g)
    (h : Copies (T R (withinGroup Γ)) n) : Copies (T R Δ) n := by
  let := compact_closure Γ
  exact compact_change _ _ (dense_within Γ) hΔ (f.comp Γ.topologicalClosure.subtype)
    (hf.comp continuous_subtype_val) (hi.comp Subtype.val_injective) g hg hj
    (by rw [← Subgroup.map_map, withinGroup,Subgroup.map_subgroupOf_eq_of_le
        Γ.le_topologicalClosure, hh]) h

theorem transfer_to {p a c : ℕ} [Fact p.Prime] {A : Type} [CommGroup A]
    [TopologicalSpace A] [CompactSpace A] [IsTopologicalGroup A]
    [CompactSpace H] [T2Space W] (Δ Λ : Subgroup A) (hl : Λ ≤ Δ)
    (ha : 0 < a) (hindex : Λ.relIndex Δ ∣ p^c) (B : Subgroup H) (hb : Dense (B : Set H))
    (f : A →* W) (hf : Continuous f) (hi : Function.Injective f)
    (g : H →* W) (hg : Continuous g) (hj : Function.Injective g) (hh : Λ.map f = B.map g)
    (h : Copies (T R (withinGroup Δ)) (p^(a+c))) : Copies (T R B) (p^a) := by
  let := compact_closure Δ
  exact closed_change _ _ hb (f.comp Δ.topologicalClosure.subtype)
    (hf.comp continuous_subtype_val) (hi.comp Subtype.val_injective) g hg hj
    (by rw [← Subgroup.map_map,Subgroup.map_subgroupOf_eq_of_le
        (hl.trans Δ.le_topologicalClosure),hh]) (descend_order Δ Λ hl ha hindex h)

end

end TwoGenerators
