module

public import OpenSubgroups
public import Mathlib.GroupTheory.Schreier

/-!
Change of topological group coordinates for balanced tensors. Density
and abstract finite generation both pass to the intersection with an
open subgroup of a compact group.
-/

@[expose] public section

noncomputable section
namespace CompletedMaps

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (Γ : Subgroup G) (f : G ≃ₜ* H)

abbrev transport : Subgroup H := Γ.map f.toMulEquiv.toMonoidHom

theorem transport_fg (hg : Γ.FG) : (transport Γ f).FG := by
  obtain ⟨s,hs,hfin⟩ := (Subgroup.fg_iff Γ).mp hg
  refine (Subgroup.fg_iff _).mpr ⟨_,?_,hfin.image f.toMulEquiv.toMonoidHom⟩
  rw [← MonoidHom.map_closure,hs]

theorem transport_dense (hd : Dense (Γ : Set G)) : Dense (transport Γ f : Set H) := by
  intro y
  exact image_closure_subset_closure_image f.toHomeomorph.continuous
    ⟨f.symm y,hd _,f.apply_symm_apply y⟩

variable (U : Subgroup G)

theorem dense_open (ho : IsOpen (U : Set G)) (hd : Dense (Γ : Set G)) :
    Dense (Γ.comap U.subtype : Set U) := by
  refine dense_iff_inter_open.mpr fun s hs hne => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := hd.exists_mem_open (ho.isOpenMap_subtype_val s hs)
    (hne.image Subtype.val)
  exact ⟨y,hy,hx⟩

theorem fg_open [IsTopologicalGroup G] [CompactSpace G] (ho : IsOpen (U : Set G))
    (hg : Γ.FG) : (Γ.comap U.subtype).FG := by
  let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hg
  let : Finite (G ⧸ U) := U.quotient_finite_of_isOpen ho
  let : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let V := U.comap Γ.subtype
  let : V.FiniteIndex := by unfold V; infer_instance
  let : Group.FG V := V.fg_of_index_ne_zero
  let a : V →* Γ.comap U.subtype :=
    { toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f := a)
    (fun x => ⟨⟨⟨x.val.val,x.property⟩,x.val.property⟩,rfl⟩))

variable (R : Type) [CommRing R]
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 100000

attribute [local instance 2000] tensorGroup tensorMonoid tensorModule

def tensorTransport : T R Γ ≃ₗ[R] T R (transport Γ f) := by
  let i := f.toMulEquiv.toMonoidHom
  let j := f.symm.toMulEquiv.toMonoidHom
  have hi : Continuous i := f.toHomeomorph.continuous
  have hj : Continuous j := f.symm.toHomeomorph.continuous
  have ha (x : G) (hx : x ∈ Γ) : i x ∈ transport Γ f := ⟨x,hx,rfl⟩
  have hb (y : H) (hy : y ∈ transport Γ f) : j y ∈ Γ := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact (show j (i x) = x from f.symm_apply_apply x).symm ▸ hx
  refine LinearEquiv.ofLinearMap (pushTensor Γ R _ i hi ha) (pushTensor _ R Γ j hj hb) ?_ ?_
  · exact LinearMap.ext (tensor_ext (transport Γ f) _ _ (fun x y =>
      congrArg₂ (fun a b => pair R (transport Γ f) a b)
        (push_split j hj i hi f.apply_symm_apply x) (push_split j hj i hi f.apply_symm_apply y)))
  exact LinearMap.ext (tensor_ext Γ _ _ (fun x y =>
    congrArg₂ (fun a b => pair R Γ a b)
      (push_split i hi j hj f.symm_apply_apply x) (push_split i hi j hj f.symm_apply_apply y)))

theorem open_coordinates [IsTopologicalGroup G] [CompactSpace G] (ho : IsOpen (U : Set G))
    (hd : Dense (Γ : Set G)) (e : U ≃ₜ* H) :
    Nonempty (T R Γ ≃ₗ[R] ((G ⧸ U) → T R (transport (Γ.comap U.subtype) e))) := by
  obtain ⟨g⟩ := open_formula U ho Γ R hd
  exact ⟨g.trans (LinearEquiv.piCongrRight (R := R)
    (φ := fun _ : G ⧸ U => T R (Γ.comap U.subtype))
    (ψ := fun _ => T R (transport (Γ.comap U.subtype) e)) fun _ => tensorTransport (Γ.comap U.subtype) e R)⟩

end CompletedMaps
end
