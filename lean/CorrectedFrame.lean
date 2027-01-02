module

public import FullLines

/-!
Thickened degree-two representatives in the full complex. Pass to auxiliary
primes for the basis change, without rotating the weakly regular sequence.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal
open Module PlaneKoszul DiagonalRegular RingTheory.Sequence
variable {I J K G R S : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommGroup G]
    [CommRing R] [CommRing S]
local notation "H" => I ⊕ Option K

/-- Use the distinguished direction first. No permutation of a weakly
regular sequence over a non-local ring is being assumed. -/
theorem initial_blocks (a : J → R) (e : Basis H R (J → R)) (Z : Submodule R (J → R))
    (h : IsWeaklyRegular R
      (form a (e (.inr none)) :: (Finset.univ : Finset I).toList.map
        (fun i => form a (e (.inl i)))))
    (hz : ∀ i, e (.inr (some i)) ∈ Z ∧ form a (e (.inr (some i))) = 0) :
    (differential (form a)).ker ≤ third (form a) ⊔ square Z := by
  let s : List H := Sum.inr none :: Finset.univ.toList.map Sum.inl
  let t : List H := Finset.univ.toList.map (fun i => Sum.inr (some i))
  have hs : s.Nodup := List.nodup_cons.mpr
    ⟨by simp,Finset.univ.nodup_toList.map Sum.inl_injective⟩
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

variable (b : Basis J ℤ G) (c : Basis (I ⊕ Option K) ℤ G)
  {δ : G → R} {D : G → J → R} (hD : Words b δ D) (t : K → R)
local notation "a" => δ ∘ b
local notation "w" => frame c D t

include hD in
theorem at_full_prime (P : Ideal R) (f : R →+* S)
    (hp : P ≤ Ideal.comap f (⊥ : Ideal S).jacobson) (hr : ∀ i, δ (b i) ∈ P)
    (h : IsWeaklyRegular S
      (f (δ (c (.inr none))) :: Finset.univ.toList.map (fun i => f (δ (c (.inl i))))))
    (Z : Submodule R (J → R))
    (hz : ∀ i, w (.inr (some i)) ∈ Z ∧ form (a) (w (.inr (some i))) = 0) :
    (differential (form (f ∘ a))).ker ≤
      third (form (f ∘ a)) ⊔ square ((vectors f).image Z) := by
  obtain ⟨e,he⟩ := change_frame b c f P hp D (hD.first P hr) t
  apply initial_blocks _ e
  · simp only [he,form_vectors,frame,hD.eval]
    exact h
  intro i
  rw [he,form_vectors,(hz i).2,map_zero]
  exact ⟨(vectors f).mem_image (hz i).1,rfl⟩

include hD in
theorem full_frame [LinearOrder J]
    (h : IsWeaklyRegular R
      (δ (c (.inr none)) :: Finset.univ.toList.map (fun i => δ (c (.inl i)))))
    (Z : Submodule R (J → R))
    (hz : ∀ i, w (.inr (some i)) ∈ Z ∧ form (a) (w (.inr (some i))) = 0) :
    (differential (form (a))).ker ≤ third (form (a)) ⊔ square Z := by
  intro z h₀
  let N := third (form (a)) ⊔ square Z
  change z ∈ N
  rw [← sat_bot N]
  apply local_test
  intro P hp _
  by_cases hr : ∀ i, δ (b i) ∈ P
  · let f := algebraMap R (Localization.AtPrime P)
    have hf : P ≤ Ideal.comap f (⊥ : Ideal (Localization.AtPrime P)).jacobson :=
      fun _ hu => jac_local P (RingHom.id _) Function.surjective_id hu
    have ht := transfer f (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ P.primeCompl)) h
    rw [List.map_cons,List.map_map] at ht
    have hFrame := at_full_prime b c hD t P f hf hr ht Z hz
    apply (Chart.loc P.primeCompl (Localization.AtPrime P)).wedge_descent (N:=N) (by
      intro u hu v
      rw [Ideal.mem_bot.mp hu,zero_smul]
      exact N.zero_mem)
    have hw : (wedges f).map z ∈ (differential (form (f ∘ a))).ker := by
      rw [LinearMap.mem_ker,diff_wedges,show differential (form (a)) z = 0 from h₀,map_zero]
    exact (sup_le ((third_image f (a)).trans ((wedges f).image_mono le_sup_left))
      ((square_image f Z).trans ((wedges f).image_mono le_sup_right))) (hFrame hw)
  obtain ⟨i,hi⟩ := not_forall.mp hr
  obtain ⟨r,hr,he⟩ := (clear_unit (a) (M:=P.primeCompl) (i:=i) hi).2 h₀
  exact ⟨r,hr,Submodule.mem_sup_left he⟩

end SeriesLocal
end
