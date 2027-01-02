module

public import RegularCuts
public import KoszulBase
public import ExteriorReduction

/-!
Passing a chart through a scalar quotient. Local exactness clears ordinary
cycles in every positive exterior degree, over the original coefficient ring.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal

theorem Chart.factor {R S W : Type} [CommRing R] [CommRing S] [CommRing W]
    {r : R →+* S} {f : S →+* W} {M : Submonoid R} (ho : Function.Surjective r)
    (h : Chart (f.comp r) M (RingHom.ker r)) : Chart f (M.map r) ⊥ := by
  constructor
  · intro t
    obtain ⟨s,hs,u,hu⟩ := h.numer t
    exact ⟨_,⟨s,hs,rfl⟩,r u,hu⟩
  · intro z hz
    obtain ⟨w,rfl⟩ := ho z
    obtain ⟨s,hs,e⟩ := h.zero w hz
    exact ⟨_,⟨s,hs,rfl⟩,Ideal.mem_bot.mpr (by rw [← map_mul];exact e)⟩

theorem reduced_chart {R S W : Type} [CommRing R] [CommRing S] [CommRing W]
    {r : R →+* S} {M : Submonoid R} (ho : Function.Surjective r)
    {x : R} (hk : RingHom.ker r = Ideal.span {x}) (g : R →+* W) (hg : g.Flat)
    (h : Chart g M ⊥) :
    ∃ f : S →+* W ⧸ Ideal.span {g x}, Chart f (M.map r) ⊥ ∧
      ∀ t, f (r t) = Ideal.Quotient.mk _ (g t) := by
  obtain ⟨f,_,hf⟩ := DiagonalRegular.reduce_flat r ho _ hk g hg
  refine ⟨f, Chart.factor ho ?_, hf⟩
  have he : f.comp r = (Ideal.Quotient.mk (Ideal.span {g x})).comp g := RingHom.ext hf
  rw [he,hk]
  simpa only [bot_sup_eq] using h.quotient x

end SeriesLocal
end

noncomputable section
namespace KoszulExterior
open SeriesLocal Module

variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [LinearOrder I]
  (f : R →+* S)
local notation "L" n:max => (⋀[R]^n (I → R))
local notation "N" n:max => (⋀[S]^n (I → S))

def extendTerm (n : ℕ) : Extend f (L n) (N n) :=
  ⟨(send (I:=I) f n).toAddMonoidHom,fun r w => map_smulₛₗ (send f n) r w⟩

omit [LinearOrder I] in
theorem commutes (a : I → R) (n : ℕ) (w : L (n+1)) :
    (extendTerm f n).map (boundary (form a) n w) =
      boundary (form (f ∘ a)) n ((extendTerm f (n+1)).map w) :=
  send_boundary f (d:=form a) (d':=form (f ∘ a)) (fun v => (form_vectors f a v).symm) n w

theorem range_descends (a : I → R) (n : ℕ) (w : N (n+1)) :
    boundary (form (f ∘ a)) n w ∈
      (extendTerm f n).image (boundary (form a) n).range := by
  let H := (extendTerm f n).image (boundary (form a) n).range
  have h : w ∈ (extendTerm f (n+1)).image ⊤ := by
    rw [(extendTerm (I:=I) f (n+1)).image_top _ _ (send_basis (I:=I) f (n+1))]
    trivial
  induction h using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,_,rfl⟩ := hz
    rw [← commutes]
    exact (extendTerm f n).mem_image ⟨z,rfl⟩
  | zero => rw [map_zero]; exact H.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact H.add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact H.smul_mem r hx

variable {f} {M : Submonoid R}

theorem clear_positive (h : Chart f M ⊥) (a : I → R) (n : ℕ)
    (he : Function.Exact (boundary (form (f ∘ a)) (n+1)) (boundary (form (f ∘ a)) n)) :
    (boundary (form a) n).ker ≤ sat M (boundary (form a) (n+1)).range := by
  intro z hz
  have hw : boundary (form (f ∘ a)) n ((extendTerm f (n+1)).map z) = 0 := by
    rw [← commutes,show boundary (form a) n z = 0 from hz,map_zero]
  obtain ⟨w,hw⟩ := (he _).mp hw
  apply (extendTerm f (n+1)).descend h _ _ (send_basis (I:=I) f (n+1)) (by
    intro t ht u
    rw [Ideal.mem_bot.mp ht,zero_smul]
    exact Submodule.zero_mem _)
  rw [← hw]
  exact range_descends f a _ w

end KoszulExterior
end
