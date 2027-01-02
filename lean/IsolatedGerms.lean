module

public import LinePair

/-!
A local generation test sufficient for integral representatives on the two-open cover.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal
open Support PlaneKoszul
variable {A R S I : Type} [CommRing A] [CommRing R] [CommRing S] [Fintype I]
  (a : I → R) (r : R →+* S)
local notation "K" => low (form (r ∘ a))

variable [IsNoetherianRing A] {F : Points A} (P : F.set)
  (g : A →+* R) (x y : A) (E : ℕ → Set (I → R))
local notation "j" => RingHom.comp r g

/-- All local classes have representatives before scalar reduction. -/
def Isolated : Prop :=
  ∃ H : (K).StalkData F (j) x y, ∀ z : F.Stalk (j) (K).First P,
    ∃ (n k : ℕ) (v : I → R) (w : ⋀[R]^2 (I → R))
      (hv : form a v = 0) (hw : differential (form a) w = g x ^ (n+1) • v),
      w ∈ square (Submodule.span R (E (n+1))) ∧
      let t := reducedPair a r (linePair a (g x) (g y) (n+1) (k+1) v w hv hw)
      let u := (K).oneAt ((j) x) ((j) y) 0 (n+1+(k+1)) (Submodule.Quotient.mk t)
      H.germs u P = z ∧ ∀ Q : F.set, Q ≠ P → H.germs u Q = 0

theorem isolated_of_generation (ho : Function.Surjective r)
    (hy : y ∉ P.val) (hp : x ∈ P.val) (hx : ∀ Q : F.set, x ∈ Q.val → Q = P)
    (H : (K).StalkData F (j) x y) (hl : GeneratedAt a r P.val g x E) :
    Isolated a r P g x y E := by
  refine ⟨H, fun z => ?_⟩
  obtain ⟨n,k,v,hv,⟨w,h₀,hw⟩,he⟩ := represent_stalk P g x y E ho hy hp hx H.right hl z
  exact ⟨n,k,v,w,hv,hw,h₀,linePair_germs P g x y H hy hx z _ _ v w hv hw he⟩

end SeriesLocal
end
