module

public import AffineTopology
public import AmbientChange

/-!
# Retraction to the plane and the open translation kernel
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct
variable {p b : ℕ} [hp : Fact p.Prime]
  {V D : Type} [CommGroup V] [CommGroup D]
open Topology Filter
variable [TopologicalSpace V] [TopologicalSpace D]
variable [IsTopologicalGroup V] [IsTopologicalGroup D]
open CompletedMaps
attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

variable (z : Time p b → D) (g : Fin 6 → V) (t : D)

def embedLine (hd : Dense (Subgroup.closure (Set.range g) : Set V)) :
    V →* baseGroup z g t :=
  ((front p b V D).comp (col (0 : Slot p b))).codRestrict (baseGroup z g t)
    (base_col z g t hd 0)

def readLine : baseGroup z g t →* V :=
  (Pi.evalMonoidHom (fun _ : Slot p b => V) 0).comp
    ((MonoidHom.fst _ _).comp (baseGroup z g t).subtype)

theorem embed_cont (hd : Dense (Subgroup.closure (Set.range g) : Set V)) :
    Continuous (embedLine z g t hd) :=
  (cont_front.comp (cont_col (0 : Slot p b))).subtype_mk (base_col z g t hd 0)

theorem read_cont : Continuous (readLine z g t) :=
  (continuous_apply (0 : Slot p b)).comp continuous_subtype_val.fst

theorem reads_back (hd : Dense (Subgroup.closure (Set.range g) : Set V)) :
    Function.LeftInverse (readLine z g t) (embedLine z g t hd) :=
  fun x => at_zero x

theorem copies_base {R : Type} [CommRing R] {n : ℕ}
    (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (h : Survival.Copies (T R (Subgroup.closure (Set.range g))) n) :
    Survival.Copies (T R (withinGroup (extended z g t))) n :=
  copies_retract (embedLine z g t hd) (embed_cont z g t hd)
    (fun _ hx => ⟨column_mem g _ hx _, (back z g t).one_mem⟩)
    (readLine z g t) (read_cont z g t) (fun _ hx => lattice_eval g _ hx.1 0)
    (reads_back z g t hd) h

def kerMap (H : Subgroup (S p b V D)) : (projection H).ker →* S p b V D :=
  H.subtype.comp (projection H).ker.subtype

omit [IsTopologicalGroup V] [IsTopologicalGroup D] in
theorem kerMap_cont (H : Subgroup (S p b V D)) : Continuous (kerMap H) :=
  continuous_subtype_val.comp continuous_subtype_val

omit [TopologicalSpace V] [TopologicalSpace D] [IsTopologicalGroup V] [IsTopologicalGroup D] in
theorem kerMap_inj (H : Subgroup (S p b V D)) :
    Function.Injective (kerMap H) := Subtype.val_injective.comp Subtype.val_injective

theorem kernel_image :
    (translations z g t).map (inl (φ:=move)) =
      ((withinGroup (generated z g t)).comap (projection (ambient z g t)).ker.subtype).map
        (kerMap (ambient z g t)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨⟨inl x,(generated z g t).le_topologicalClosure hx⟩,rfl⟩,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have he : inl x.val.val.left = kerMap (ambient z g t) x :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp x.property).symm
    exact ⟨_,(show inl x.val.val.left ∈ generated z g t from he.symm ▸
      (show kerMap (ambient z g t) x ∈ generated z g t from hx)),he⟩

theorem two_copies [CompactSpace V] [CompactSpace D] [T2Space V] [T2Space D]
    {R : Type} [CommRing R] {a : ℕ} (ha : 0 < a) (hN : 6 ≤ N p b)
    (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (ho : IsOpen ((projection (ambient z g t)).ker : Set (ambient z g t)))
    (h : Survival.Copies (T R (Subgroup.closure (Set.range g))) (p^(a+cost p b))) :
    Survival.Copies (T R (withinGroup (generated z g t))) (p^a) := by
  let := compact_closure (generated z g t)
  let K := (projection (ambient z g t)).ker
  let hc : IsClosed (K : Set (ambient z g t)) := K.isClosed_of_isOpen ho
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  refine Survival.from_open _ K (dense_within _) ho ?_
  exact transfer_to _ _ (translations_le z g t) ha (uniform_index z g t hN)
    _ (dense_intersection K ho _ (dense_within _))
    inl cont_inl inl_injective (kerMap _) (kerMap_cont _) (kerMap_inj _)
    (kernel_image z g t) (copies_base z g t hd h)

theorem kernel_closure [CompactSpace V] [CompactSpace D] [T2Space V] [T2Space D]
    (ho : IsOpen ((projection (ambient z g t)).ker : Set (ambient z g t))) :
    (translations z g t).topologicalClosure = (ambient z g t).comap inl := by
  let := compact_closure (generated z g t)
  let K := (projection (ambient z g t)).ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp (K.isClosed_of_isOpen ho).isCompact
  have he := dense_image _ (dense_intersection K ho _ (dense_within (generated z g t)))
    (kerMap (ambient z g t)) (kerMap_cont _) (kerMap_inj _)
  rw [← kernel_image,Subgroup.coe_map,
    (cont_inl.isClosedEmbedding inl_injective).closure_image_eq] at he
  refine le_antisymm ((translations z g t).topologicalClosure_minimal
    (fun _ hx => (generated z g t).le_topologicalClosure hx)
    ((generated z g t).isClosed_topologicalClosure.preimage cont_inl)) (fun x hx => ?_)
  have hh : inl x ∈ ((kerMap (ambient z g t)).range : Set (S p b V D)) :=
    ⟨⟨⟨inl x,hx⟩,rfl⟩,rfl⟩
  rw [← he] at hh
  exact hh.elim fun _ h => inl_injective h.2 ▸ h.1

end

end TwoGenerators
