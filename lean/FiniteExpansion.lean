module

public import PolynomialRegular

/-!
Unique expansion in a finite family implies flatness. Transport it
along ring isomorphisms and descend it to scalar quotients.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
variable {R S R' S' I : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  [Fintype I] {f : R →+* S} {b : I → S}

def Expansion (f : R →+* S) (b : I → S) : Prop :=
  Function.Bijective (fun c : I → R => ∑ i, f (c i) * b i)

theorem Expansion.transport (h : Expansion f b) (e : R' ≃+* R) (g : S ≃+* S') :
    Expansion (g.toRingHom.comp (f.comp e.toRingHom)) (g ∘ b) := by
  have he : Function.Bijective (fun c : I → R' => e ∘ c) := by
    refine ⟨fun c d hcd => funext fun i => e.injective (congrFun hcd i),?_⟩
    exact fun c => ⟨e.symm ∘ c,funext fun i => e.apply_symm_apply (c i)⟩
  unfold Expansion at *
  have ht := g.bijective.comp (h.comp he)
  simp only [Function.comp_def,map_sum,map_mul] at ht
  exact ht

theorem Expansion.flat (h : Expansion f b) : f.Flat := by
  let := f.toAlgebra
  let t : (I → R) →ₗ[R] S :=
    { toFun := fun c => ∑ i, f (c i) * b i
      map_add' := by
        intro c d
        simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← Finset.mul_sum,
          RingHom.id_apply,Algebra.smul_def]
        rfl }
  exact RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.of_linearEquiv (LinearEquiv.ofBijective t h).symm)

theorem Expansion.reduce (h : Expansion f b) (r : R →+* R') (s : S →+* S')
    (hr : Function.Surjective r) (hs : Function.Surjective s) {t : R} (ht : r t = 0)
    (hk : ∀ z, s z = 0 → f t ∣ z)
    (f' : R' →+* S') (he : ∀ z, f' (r z) = s (f z)) :
    Expansion f' (s ∘ b) := by
  let F := fun c : I → R => ∑ i, f (c i) * b i
  let G := fun c : I → R' => ∑ i, f' (c i) * (s ∘ b) i
  have H : ∀ c, G (r ∘ c) = s (F c) := by
    intro c
    simp only [F,G,map_sum,map_mul,Function.comp_apply,he]
  change Function.Bijective F at h
  change Function.Bijective G
  constructor
  · intro c d heq
    choose x hx using (fun i => hr (c i))
    choose y hy using (fun i => hr (d i))
    have hc : r ∘ x = c := funext hx
    have hd : r ∘ y = d := funext hy
    rw [← hc,← hd,H,H] at heq
    obtain ⟨z,hz⟩ := hk _ (by rw [map_sub,heq,sub_self] : s (F x - F y) = 0)
    obtain ⟨w,rfl⟩ := h.2 z
    have ha : x - y = t • w := by
      apply h.1
      simpa only [F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,sub_mul,
        Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using hz
    funext i
    have hi := congrArg r (congrFun ha i)
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,ht,zero_mul,hx,hy,
      sub_eq_zero] using hi
  · intro z
    obtain ⟨a,rfl⟩ := hs z
    obtain ⟨c,rfl⟩ := h.2 a
    exact ⟨_,H c⟩

end PlaneDiagonal
end
