module

public import MarkedWedges
public import LineDivision

/-!
Lifting representatives through coefficient reduction: the divided boundary is
integral and the original wedge lies in the square of the marked word space.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal
open Module PlaneKoszul
variable {I R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Fintype I]
  (a : I → R) (X : R) (E : Set (I → R))
local notation "Z" => Submodule.span R E

/-- Integral cycles obtained by dividing boundaries of marked wedges. -/
def numerators : Submodule R (I → R) where
  carrier := {v | form a v = 0 ∧ ∃ w ∈ square (Z), differential (form a) w = X • v}
  zero_mem' := ⟨map_zero _,0,Submodule.zero_mem _,by rw [map_zero,smul_zero]⟩
  add_mem' := by
    rintro u v ⟨hu,w,hw,hw'⟩ ⟨hv,t,ht,ht'⟩
    refine ⟨by rw [map_add,hu,hv,add_zero],_,Submodule.add_mem _ hw ht,?_⟩
    rw [map_add,hw',ht',smul_add]
  smul_mem' := by
    rintro r u ⟨hu,w,hw,hw'⟩
    refine ⟨by rw [map_smul,hu,smul_zero],_,Submodule.smul_mem _ r hw,?_⟩
    rw [map_smul,hw',smul_comm]

variable (r : R →+* S)

def admitted : Submodule S (I → S) :=
  (differential (form (r ∘ a))).range ⊔ (vectors r).image (numerators a X E)

theorem marked (hE : ∀ u ∈ E, X ∣ form a u) :
    square ((vectors r).image (Z)) ≤ divisible (r ∘ a) (r X) (admitted a X E r) := by
  apply (square_image r (Z)).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  have hw' : ∀ t ∈ square (Z), (wedges r).map t ∈
      divisible (r ∘ a) (r X) (admitted a X E r) := by
    let N : Submodule R (⋀[R]^2 (I → R)) :=
      (divisible (r ∘ a) (r X) (admitted a X E r)).comap
        (show (⋀[R]^2 (I → R)) →ₛₗ[r] (⋀[S]^2 (I → S)) from
          ⟨(wedges r).map.toAddHom,(wedges r).smul⟩)
    suffices square (Z) ≤ N from fun _ ht => this ht
    apply sq_span
    intro u hu v hv
    obtain ⟨z,hz,hz'⟩ := PlaneDiagonal.divided_wedge (form a) (hE u hu) (hE v hv)
    have he : z ∈ numerators a X E :=
      ⟨hz,_,Submodule.subset_span ⟨u,Submodule.subset_span hu,v,Submodule.subset_span hv,rfl⟩,hz'⟩
    refine ⟨_,Submodule.mem_sup_right ((vectors r).mem_image he),?_⟩
    change differential _ ((wedges r).map _) = _
    rw [diff_wedges,hz',(vectors r).smul]
  exact hw' _ hw

theorem local_numerator [LinearOrder I] (hr : Function.Surjective r)
    (hx : IsSMulRegular (I → S) (r X)) (hE : ∀ u ∈ E, X ∣ form a u)
    {f : S →+* T} {M : Submonoid S} (hc : Chart f M (Ideal.span {r X})) (hf : f (r X) = 0)
    (h : (differential (form (f ∘ r ∘ a))).ker ≤
      third (form (f ∘ r ∘ a)) ⊔ square ((vectors f).image ((vectors r).image (Z))))
    (z : I → S) (hz : r X • z ∈ (differential (form (r ∘ a))).range) :
    ∃ s ∈ M, ∃ v ∈ numerators a X E,
      s • z - (vectors r).map v ∈ (differential (form (r ∘ a))).range := by
  have hb : (differential (form (r ∘ a))).range ≤ admitted a X E r := le_sup_left
  obtain ⟨s,hs,he⟩ := local_line _ hx hb hc hf _ (marked a X E r hE) h z hz
  obtain ⟨u,hu,w,hw,hw'⟩ := Submodule.mem_sup.mp he
  obtain ⟨t,ht,v,hv,ht'⟩ := (vectors r).clear (Chart.of_onto hr le_rfl) hw
  rw [Submonoid.mem_bot.mp ht,map_one,one_smul] at ht'
  refine ⟨s,hs,v,hv,?_⟩
  rw [← ht',← hw',add_sub_cancel_right]
  exact hu

end SeriesLocal
end
