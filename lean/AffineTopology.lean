module

public import ProductLattice
public import PadicPlane

/-!
# Topology of the affine semidirect product
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct
variable {p b : ℕ} [hp : Fact p.Prime]
  {V D : Type} [CommGroup V] [CommGroup D]
open Topology Filter
variable [TopologicalSpace V] [TopologicalSpace D]

instance ptTop : TopologicalSpace (PT p b) := ⊥
instance ptDiscrete : DiscreteTopology (PT p b) := ⟨rfl⟩

instance affineTop : TopologicalSpace (S p b V D) :=
  TopologicalSpace.induced (equivProd (φ := move (p:=p) (b:=b) (V:=V) (D:=D))) inferInstance

def affineHomeo : S p b V D ≃ₜ L p b V D × PT p b :=
  equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

instance affineCompact [CompactSpace V] [CompactSpace D] : CompactSpace (S p b V D) :=
  affineHomeo.symm.compactSpace

instance affineSep [T2Space V] [T2Space D] : T2Space (S p b V D) :=
  affineHomeo.symm.t2Space

instance affineTd [TotallyDisconnectedSpace V] [TotallyDisconnectedSpace D] :
    TotallyDisconnectedSpace (S p b V D) := affineHomeo.symm.totallyDisconnectedSpace

theorem cont_left : Continuous (left : S p b V D → L p b V D) :=
  (affineHomeo (p:=p) (b:=b) (V:=V) (D:=D)).continuous.fst

theorem cont_right : Continuous (right : S p b V D → PT p b) :=
  (affineHomeo (p:=p) (b:=b) (V:=V) (D:=D)).continuous.snd

theorem cont_inl : Continuous (inl : L p b V D → S p b V D) :=
  (affineHomeo (p:=p) (b:=b) (V:=V) (D:=D)).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := 1)))

theorem cont_move (g : PT p b) : Continuous (move (V := V) (D := D) g) :=
  (continuous_pi (fun k => (continuous_apply (aff g⁻¹ k)).comp continuous_fst)).prodMk
    ((continuous_pi (fun k => (continuous_apply (shift g⁻¹ k)).comp
      continuous_snd.fst)).prodMk continuous_snd.snd)

theorem varies {Z : Type} [TopologicalSpace Z] {u : Z → PT p b}
    {x : Z → L p b V D} (hu : Continuous u) (hx : Continuous x) :
    Continuous (fun a => move (u a) (x a)) :=
  continuous_iff_continuousAt.mpr fun a =>
    ((cont_move (u a)).comp hx).continuousAt.congr
      ((show ∀ᶠ z in 𝓝 a, u z = u a from
        hu.continuousAt.preimage_mem_nhds ((isOpen_discrete {u a}).mem_nhds rfl)).mono
        (fun z e => congrArg (fun i => move i (x z)) e.symm))

theorem cont_pair {Z : Type} [TopologicalSpace Z] {f : Z → S p b V D}
    (hx : Continuous (fun a => (f a).left)) (hu : Continuous (fun a => (f a).right)) :
    Continuous f :=
  (affineHomeo.comp_continuous_iff (f := f)).mp (hx.prodMk hu)

variable [IsTopologicalGroup V] [IsTopologicalGroup D]

instance affineGroup : IsTopologicalGroup (S p b V D) where
  continuous_mul := cont_pair
    ((cont_left.comp continuous_fst).mul (varies (cont_right.comp continuous_fst)
      (cont_left.comp continuous_snd)))
    ((cont_right.comp continuous_fst).mul (cont_right.comp continuous_snd))
  continuous_inv := cont_pair (varies cont_right.inv cont_left.inv) cont_right.inv

omit hp in
theorem cont_col (k : Slot p b) : Continuous (col (V := V) k) := by
  refine continuous_pi fun i => ?_
  simp only [col_apply]
  split_ifs <;> apply Continuous.div' <;> first | exact continuous_id | exact continuous_const

variable (z : Time p b → D) (g : Fin 6 → V) (t : D)

omit hp [IsTopologicalGroup V] [IsTopologicalGroup D] in
theorem cont_front : Continuous (front p b V D) :=
  continuous_id.prodMk continuous_const

abbrev ambient := (generated z g t).topologicalClosure
abbrev baseGroup := (extended z g t).topologicalClosure

theorem base_col (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (k : Slot p b) (x : V) : front p b V D (col k x) ∈ baseGroup z g t :=
  closure_minimal (t := (front p b V D ∘ col k) ⁻¹' (baseGroup z g t : Set (L p b V D)))
    (fun _ hx => (extended z g t).le_topologicalClosure ⟨column_mem g _ hx k,
      (back z g t).one_mem⟩)
    ((extended z g t).isClosed_topologicalClosure.preimage (cont_front.comp (cont_col k))) (hd x)

theorem ambient_col (hN : 6 ≤ N p b) (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (k : Slot p b) (x : V) :
    inl (front p b V D ((col k x)^(p^(b+2)))) ∈ ambient z g t :=
  closure_minimal (t := (fun y => inl (front p b V D ((col k y)^(p^(b+2))))) ⁻¹'
      (ambient z g t : Set (S p b V D)))
    (fun y hy => (generated z g t).le_topologicalClosure (pure z g t hN y hy k))
    ((generated z g t).isClosed_topologicalClosure.preimage
      (cont_inl.comp (cont_front.comp ((cont_col k).pow _)))) (hd x)

omit [TopologicalSpace V] [TopologicalSpace D] [IsTopologicalGroup V] [IsTopologicalGroup D] in
theorem quotient_Y (f : Fin 6 → V) :
    Y p b f t / Y p b g t =
      inl (front p b V D ((pack p b f)/(pack p b g))) :=
  (cancel_right (Y p b f t) (Y p b g t) rfl).trans (congrArg (inl (φ:=move (p:=p) (b:=b) (V:=V) (D:=D))) (Prod.ext rfl
    (show (1,t) / ((1,t) : E p b D) = 1 from div_self' _)))

theorem compare_Y (hN : 6 ≤ N p b) (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (f : Fin 6 → V) (hdiff : ∀ i, ∃ x : V, f i / g i = x^(p^(b+2))) :
    Y p b f t / Y p b g t ∈ ambient z g t := by
  rw [quotient_Y,pack,pack,← Finset.prod_div_distrib]
  refine (((ambient z g t).comap inl).comap (front p b V D)).prod_mem
    (t := Finset.univ) (f := fun i : Fin 6 =>
      col (i.val : Slot p b) (f i) / col (i.val : Slot p b) (g i)) fun i _ => ?_
  obtain ⟨x,hx⟩ := hdiff i
  rw [← map_div,hx,map_pow]
  exact ambient_col z g t hN hd _ x

theorem ambient_le (hN : 6 ≤ N p b) (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (f : Fin 6 → V) (hdiff : ∀ i, ∃ x : V, f i / g i = x^(p^(b+2))) :
    ambient z f t ≤ ambient z g t := by
  refine (generated z f t).topologicalClosure_minimal
    ((Subgroup.closure_le _).mpr ?_) (generated z g t).isClosed_topologicalClosure
  exact Set.insert_subset ((generated z g t).le_topologicalClosure (x_mem z g t))
    (Set.singleton_subset_iff.mpr (by
      simpa only [div_mul_cancel,SetLike.mem_coe] using (ambient z g t).mul_mem
        (compare_Y z g t hN hd f hdiff) ((generated z g t).le_topologicalClosure (y_mem z g t))))

theorem ambient_fixed (hN : 6 ≤ N p b) (hd : Dense (Subgroup.closure (Set.range g) : Set V))
    (f : Fin 6 → V) (hf : Dense (Subgroup.closure (Set.range f) : Set V))
    (hdiff : ∀ i, ∃ x : V, f i / g i = x^(p^(b+2))) :
    ambient z f t = ambient z g t :=
  le_antisymm (ambient_le z g t hN hd f hdiff)
    (ambient_le z f t hN hf g fun i =>
      let ⟨x,hx⟩ := hdiff i
      ⟨x⁻¹, by rw [inv_pow,← hx,inv_div]⟩)

omit hp in
theorem cont_columns : Continuous (columns p b (V := V)) :=
  continuous_finsetProd (f := fun (i : Fin (d p b)) (x : Fin (d p b) → V) =>
    col (i.val : Slot p b) (x i)) Finset.univ (fun i _ => (cont_col _).comp (continuous_apply i))

theorem full_lattice [CompactSpace V] [T2Space V]
    (hd : Dense (Subgroup.closure (Set.range g) : Set V)) :
    (lattice p b g).topologicalClosure = (columns p b).range := by
  refine le_antisymm ((lattice p b g).topologicalClosure_minimal
    ((Subgroup.closure_le _).mpr (fun _ ⟨i,hi⟩ =>
      hi ▸ (show basisCol p b g i ∈ (columns p b).range from
        col_in_range (i.2.val : Slot p b) (g i.1))))
      (isCompact_range cont_columns).isClosed) ?_
  rintro _ ⟨x,rfl⟩
  change (∏ i : Fin (d p b), col (i.val : Slot p b) (x i)) ∈ (lattice p b g).topologicalClosure
  exact (lattice p b g).topologicalClosure.prod_mem (t := Finset.univ)
    (f := fun i : Fin (d p b) => col (i.val : Slot p b) (x i)) fun i _ =>
      closure_minimal (s := (Subgroup.closure (Set.range g) : Set V)) (t := col (i.val : Slot p b) ⁻¹'
        ((lattice p b g).topologicalClosure : Set (U p b V)))
        (fun y hy => (lattice p b g).le_topologicalClosure (column_mem g y hy _))
        ((lattice p b g).isClosed_topologicalClosure.preimage (cont_col _)) (hd (x i))

theorem full_base [CompactSpace V] [T2Space V]
    (hd : Dense (Subgroup.closure (Set.range g) : Set V)) :
    baseGroup z g t =
      (columns p b).range.prod (back z g t).topologicalClosure := by
  rw [← full_lattice g hd]
  exact SetLike.coe_injective closure_prod_eq

end

end TwoGenerators
