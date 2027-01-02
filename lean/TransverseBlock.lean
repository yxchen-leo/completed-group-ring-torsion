module

public import PositiveKoszul
public import FullSupport

/-!
Translate a regular sequence with zero rows adjoined into exactness in
all positive degrees of the transverse part and explicit representatives in
degree two for the entire list.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior.Rows
open Module DiagonalRegular PlaneKoszul RingTheory.Sequence SeriesLocal

variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]

/-- The two conclusions for a list of transverse entries and a list of
zero entries. In degree two we retain the actual submodule of representatives. -/
def LineHomology (v : I → R) (c : J → R) : Prop :=
  let d := form (Sum.elim v c)
  let Z := Submodule.span R (Set.range (Pi.basisFun R (I ⊕ J) ∘ Sum.inr))
  (∀ m : ℕ, Function.Exact (boundary (form v) (m+1)) (boundary (form v) m)) ∧
    (differential d).ker ≤ third d ⊔ square Z

theorem block_homology (v : I → R) (c : J → R)
    (hr : IsWeaklyRegular R (Finset.univ.toList.map v))
    (hc : ∀ j, c j = 0) : LineHomology v c := by
  let l : List I := Finset.univ.toList
  let k : List J := Finset.univ.toList
  let b := Pi.basisFun R (I ⊕ J)
  let a := Sum.elim v c
  have hb : form a ∘ b = a := funext (form_basis a)
  constructor
  · exact acyclic (Pi.basisFun R I) (form v)
      Finset.univ.nodup_toList (by simp) (by
        rw [show form v ∘ Pi.basisFun R I = v from funext (form_basis v)]
        exact hr)
  apply line_classes b (s:=l.map Sum.inl) (t:=k.map Sum.inr)
  · rw [List.nodup_append]
    exact ⟨Finset.univ.nodup_toList.map Sum.inl_injective,
      Finset.univ.nodup_toList.map Sum.inr_injective,
      by
        intro x hx y hy
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
        simp⟩
  · rintro (i|j) <;> simp [l,k]
  · rw [hb,List.map_map]
    exact hr
  rintro _ h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  refine ⟨Submodule.subset_span (Set.mem_range_self j),?_⟩
  exact (congrFun hb (.inr j)).trans (hc j)

end KoszulExterior.Rows
end
