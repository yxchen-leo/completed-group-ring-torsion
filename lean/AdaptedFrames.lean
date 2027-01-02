module

public import KoszulBase
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Nakayama

/-!
Change to an integral basis adapted to a line. At primes containing all
group differences, the word vectors span by Nakayama. Subtracting
arbitrary multiples of the distinguished vector leaves a basis.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open Module PlaneKoszul RingTheory.Sequence

variable {I J K T G R S : Type} [CommRing R] [CommRing S] [Fintype J]
  [AddCommGroup G] (b : Basis J ℤ G)

def coords (R : Type) [CommRing R] : G →ₗ[ℤ] (J → R) :=
  b.constr ℤ (Pi.basisFun R J)

theorem coords_apply (x : G) (j : J) : coords b R x j = b.repr x j := by
  classical
  change b.constr ℤ (Pi.basisFun R J) x j = _
  rw [Basis.constr_apply_fintype]
  simp [Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply]

theorem jac_local (P : Ideal R) [P.IsPrime]
    (q : Localization.AtPrime P →+* S) (hq : Function.Surjective q)
    {r : R} (hr : r ∈ P) : q (algebraMap R (Localization.AtPrime P) r) ∈
       (⊥ : Ideal S).jacobson := by
  change algebraMap R (Localization.AtPrime P) r ∈ Ideal.comap q (⊥ : Ideal S).jacobson
  rw [Ideal.comap_jacobson_of_surjective hq]
  apply Ideal.jacobson_mono (bot_le : (⊥ : Ideal (Localization.AtPrime P)) ≤ _)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr hr

theorem words_span [Fintype T] (c : Basis T ℤ G) (f : R →+* S)
    (P : Ideal R) (hf : P ≤ Ideal.comap f (⊥ : Ideal S).jacobson)
    (D : G → J → R) (hD : ∀ x j, D x j - coords b R x j ∈ P)
    (N : Submodule S (J → S)) (hn : ∀ i, (vectors f).map (D (c i)) ∈ N) : N = ⊤ := by
  let M : Submodule S (J → S) := N ⊔ (⊥ : Ideal S).jacobson • ⊤
  have hx (i : T) : coords b S (c i) ∈ M := by
    let z := (vectors f).map (D (c i)) - coords b S (c i)
    have hz : z ∈ (⊥ : Ideal S).jacobson • (⊤ : Submodule S (J → S)) := by
      rw [← (Pi.basisFun S J).sum_repr z]
      apply Submodule.sum_mem
      intro j _
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [Pi.basisFun_repr]
      have e : f (D (c i) j - coords b R (c i) j) ∈ (⊥ : Ideal S).jacobson :=
        hf (hD (c i) j)
      simpa [z,vectors_apply,coords_apply] using e
    have he := M.sub_mem (Submodule.mem_sup_left (hn i)) (Submodule.mem_sup_right hz)
    simpa only [z,sub_sub_cancel] using he
  have htop : ⊤ ≤ M := by
    rw [← (Pi.basisFun S J).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [← b.constr_basis ℤ (Pi.basisFun S J) j]
    change coords b S (b j) ∈ M
    rw [← c.sum_repr (b j),map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_zsmul,← Int.cast_smul_eq_zsmul S]
    exact M.smul_mem _ (hx i)
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot
    Module.Finite.fg_top le_rfl htop)

theorem make_basis [Fintype T] (h : Fintype.card T = Fintype.card J)
    (v : T → J → R) (hs : Submodule.span R (Set.range v) = ⊤) :
    ∃ e : Basis T R (J → R), ∀ t, e t = v t := by
  let e := Pi.basisFun R T
  let f := e.constr R v
  have hsur : Function.Surjective f := by
    unfold f
    rw [← LinearMap.range_eq_top,Basis.constr_range,hs]
  have hb := OrzechProperty.bijective_of_surjective_of_finrank_le f hsur
    (by
      cases subsingleton_or_nontrivial R
      · simp
      rw [finrank_pi,finrank_pi,h])
  exact ⟨e.map (LinearEquiv.ofBijective f hb),fun t => e.constr_basis R v t⟩

variable [Fintype I] [Fintype K]
local notation "H" => I ⊕ Option K

theorem blocks (a : J → R) (e : Basis H R (J → R)) (Z : Submodule R (J → R))
    (h : IsWeaklyRegular R
      ((Finset.univ : Finset I).toList.map (fun i => form a (e (.inl i))) ++
        [form a (e (.inr none))]))
    (hz : ∀ i, e (.inr (some i)) ∈ Z ∧ form a (e (.inr (some i))) = 0) :
    (differential (form a)).ker ≤ third (form a) ⊔ square Z := by
  let s : List H := Finset.univ.toList.map Sum.inl ++ [Sum.inr none]
  let t : List H := Finset.univ.toList.map (fun i => Sum.inr (some i))
  have hs : s.Nodup := by
    simp only [s,List.nodup_append,List.nodup_singleton]
    refine ⟨Finset.univ.nodup_toList.map Sum.inl_injective,?_⟩
    simp
  have ht : t.Nodup := Finset.univ.nodup_toList.map
    (Sum.inr_injective.comp (Option.some_injective K))
  apply line_classes (s:=s) (t:=t) e
  · refine List.nodup_append.mpr ⟨hs,ht,?_⟩
    simp [s,t]
  · rintro (i | (_|i)) <;> simp [s,t]
  · simpa [s,List.map_map,Function.comp_def] using h
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact hz i

def frame (c : Basis (I ⊕ Option K) ℤ G) (D : G → J → R) (t : K → R) :
    I ⊕ Option K → J → R
  | .inl i => D (c (.inl i))
  | .inr none => D (c (.inr none))
  | .inr (some j) => D (c (.inr (some j))) - t j • D (c (.inr none))

theorem change_frame (c : Basis H ℤ G) (f : R →+* S)
    (P : Ideal R) (hf : P ≤ Ideal.comap f (⊥ : Ideal S).jacobson)
    (D : G → J → R) (hD : ∀ x j, D x j - coords b R x j ∈ P)
    (t : K → R) : ∃ e : Basis H S (J → S),
      ∀ i, e i = (vectors f).map (frame c D t i) := by
  apply make_basis (Fintype.card_congr (c.indexEquiv b))
  let N := Submodule.span S (Set.range fun i => (vectors f).map (frame c D t i))
  have hn (i : H) : (vectors f).map (frame c D t i) ∈ N :=
    Submodule.subset_span ⟨i,rfl⟩
  apply words_span b c f P hf D hD
  rintro (i | (_|j))
  · exact hn (.inl i)
  · exact hn (.inr none)
  have he := hn (.inr (some j))
  rw [frame,map_sub,(vectors f).smul] at he
  exact (N.sub_mem_iff_left (N.smul_mem (f (t j)) (hn (.inr none)))).mp he

theorem frame_classes (c : Basis H ℤ G) (a : J → R) (f : R →+* S)
    (P : Ideal R) (hf : P ≤ Ideal.comap f (⊥ : Ideal S).jacobson)
    (D : G → J → R) (hD : ∀ x j, D x j - coords b R x j ∈ P)
    (t : K → R)
    (h : IsWeaklyRegular S
      ((Finset.univ : Finset I).toList.map (fun i => f (form a (D (c (.inl i))))) ++
        [f (form a (D (c (.inr none))))]))
    (hz : ∀ i, f (form a (frame c D t (.inr (some i)))) = 0) :
    (differential (form (f ∘ a))).ker ≤ third (form (f ∘ a)) ⊔
      square ((vectors f).image
        (Submodule.span R (Set.range fun i => frame c D t (.inr (some i))))) := by
  obtain ⟨e,he⟩ := change_frame b c f P hf D hD t
  apply blocks _ e
  · simp only [he,form_vectors,frame]
    exact h
  intro i
  rw [he,form_vectors]
  exact ⟨(vectors f).mem_image (Submodule.subset_span ⟨i,rfl⟩),hz i⟩

end SeriesLocal
end
