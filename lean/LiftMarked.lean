module

public import CorrectedFrame
public import IntegralNumerators
public import ChartClearing

/-!
Apply the corrected frame after localizing and imposing the two thicknesses,
then recover the numerator as an integral combination of divided wedges.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal
open RingTheory.Sequence DiagonalRegular
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : Submonoid R} {g : R →+* T}

/-- Specialize the precision and the line equation successively, retaining
the order of the remaining ratios. -/
theorem two_cuts {r : R →+* S} (ho : Function.Surjective r) {q : R}
    (hk : RingHom.ker r = Ideal.span {q}) (hg : g.Flat) (h : Chart g M ⊥)
    (x : R) (l : List R) (hr : IsWeaklyRegular T (g q :: g x :: l.map g)) :
    ∃ (W : Type) (_ : CommRing W) (f : S →+* W),
      Chart f (M.map r) (Ideal.span {r x}) ∧ f (r x) = 0 ∧
      IsWeaklyRegular W (l.map (f ∘ r)) := by
  obtain ⟨u,hu,he⟩ := reduced_chart ho hk g hg h
  have H := (reduce_iff.mp hr).2
  rw [List.map_cons,List.map_map,← he,show (Ideal.Quotient.mk _ ∘ g) = u ∘ r from
    (funext he).symm] at H
  let v := Ideal.Quotient.mk (Ideal.span {u (r x)})
  have hv := (reduce_iff.mp H).2
  rw [List.map_map] at hv
  refine ⟨_,inferInstance,v.comp u,?_,Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _)),hv⟩
  simpa only [bot_sup_eq] using hu.quotient (r x)

end SeriesLocal
end

noncomputable section
namespace SeriesLocal
open Module PlaneKoszul DiagonalRegular RingTheory.Sequence
variable {I J K G R S : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommGroup G]
    [CommRing R] [CommRing S]
local notation "H" => I ⊕ Option K

variable {T : Type} [CommRing T] [LinearOrder J] (b : Basis J ℤ G)
  (c : Basis (I ⊕ Option K) ℤ G) {δ : G → R} {D : G → J → R}
  (hD : Words b δ D) (t : K → R)
  (E : Set (J → R)) (r : R →+* S) (f : S →+* T)
local notation "F" => RingHom.comp f r
local notation "a" => δ ∘ b
local notation "w" => frame c D t

include hD in
theorem reduced_frame {X : R}
    (hE : ∀ u ∈ E, X ∣ form (a) u) (hw : ∀ i, w (.inr (some i)) ∈ E)
    (hf : f (r X) = 0) (hr : IsWeaklyRegular T ((δ (c (.inr none)) ::
      Finset.univ.toList.map (fun i => δ (c (.inl i)))).map (f ∘ r))) :
    (differential (form (f ∘ r ∘ a))).ker ≤
      third (form (f ∘ r ∘ a)) ⊔ square ((vectors f).image
        ((vectors r).image (Submodule.span R E))) := by
  have hd := hD.map (F) (δ':=(F) ∘ δ) fun _ => rfl
  rw [List.map_cons,List.map_map] at hr
  refine full_frame b c hd ((F) ∘ t) hr _ ?_
  intro i
  have he : frame c ((vectors (F)).map ∘ D) ((F) ∘ t) (.inr (some i)) =
      (vectors (F)).map (w (.inr (some i))) := by
    simp only [frame,Function.comp_apply,map_sub,(vectors (F)).smul]
  rw [he]
  constructor
  · exact (vectors f).mem_image ((vectors r).mem_image (Submodule.subset_span (hw i)))
  · obtain ⟨u,hu⟩ := hE _ (hw i)
    change form ((F) ∘ a) _ = 0
    rw [form_vectors,hu,map_mul,show (F) X = 0 from hf,zero_mul]

include hD in
theorem marked_after_cuts {X : R}
    (hE : ∀ u ∈ E, X ∣ form (a) u) (hw : ∀ i, w (.inr (some i)) ∈ E)
    (ho : Function.Surjective r) {q : R} (hk : RingHom.ker r = Ideal.span {q})
    {M : Submonoid R} {g : R →+* T} (hg : g.Flat) (h : Chart g M ⊥)
    (hr : IsWeaklyRegular T (g q :: g X :: g (δ (c (.inr none))) ::
        Finset.univ.toList.map (fun i => g (δ (c (.inl i))))))
    (hx : IsSMulRegular (J → S) (r X)) (z : J → S)
    (hz : r X • z ∈ (differential (form (r ∘ a))).range) :
    ∃ s ∈ M.map r, ∃ v ∈ numerators (a) X E,
      s • z - (vectors r).map v ∈ (differential (form (r ∘ a))).range := by
  let l := δ (c (.inr none)) :: Finset.univ.toList.map (fun i => δ (c (.inl i)))
  obtain ⟨W,_,u,hu,hx',hr'⟩ := two_cuts ho hk hg h X l (by
    rw [show l = _ from rfl,List.map_cons,List.map_map];exact hr)
  exact local_numerator _ _ E r ho hx hE hu hx'
    (reduced_frame b c hD t E r u hE hw hx' hr') z hz

end SeriesLocal
end
