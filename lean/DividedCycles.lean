module

public import KoszulBase

/-!
Lift a cleared boundary, divide its boundary by the same integral
denominator and cancel in both coefficient rings. Surjectivity on cycles
implies saturation of the relations defining zeroth homology.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open PlaneKoszul SeriesLocal Module
variable {R S I : Type} [CommRing R] [CommRing S] (q : R →+* S) (ho : Function.Surjective q)

include ho in
theorem wedge_onto : Function.Surjective ((wedges q (I:=I)).map) := by
  have h (u : I → S) : ∃ v, (vectors q).map v = u := by
    choose v hv using fun i => ho (u i)
    exact ⟨v,funext hv⟩
  intro w
  induction w using PlaneKoszul.induction with
  | pure a b =>
    obtain ⟨s,rfl⟩ := h a
    obtain ⟨t,rfl⟩ := h b
    exact ⟨wed R s t,wedge_map q s t⟩
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u+v,map_add _ _ _⟩
  | smul t _ ha =>
    obtain ⟨s,rfl⟩ := ho t
    obtain ⟨u,rfl⟩ := ha
    exact ⟨s • u,(wedges q).smul _ _⟩

variable [Fintype I] {x : R} (a : I → R)

theorem differential_divisible (h : ∀ i, x ∣ a i) (w : ⋀[R]^2 (I → R)) :
    ∃ u, differential (form a) w = x • u := by
  have hd (v : I → R) : x ∣ form a v := by
    rw [form,Fintype.linearCombination_apply]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) (v i)
  induction w using PlaneKoszul.induction with
  | pure s t =>
    obtain ⟨r,hr⟩ := hd s
    obtain ⟨u,hu⟩ := hd t
    exact ⟨r • t - u • s,by rw [wedge,hr,hu,mul_smul,mul_smul,smul_sub]⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by rw [map_add,hu,hv,smul_add]⟩
  | smul t _ ha =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨t • u,by rw [map_smul,hu,smul_comm]⟩

include ho in
theorem lift_divided (h : ∀ i, x ∣ a i) (hx : IsSMulRegular R x)
    (hx' : IsSMulRegular S (q x)) {z : I → S} (w : ⋀[S]^2 (I → S))
    (hw : differential (form (q ∘ a)) w = q x • z) :
    ∃ u, form a u = 0 ∧ (vectors q).map u = z := by
  obtain ⟨w,rfl⟩ := wedge_onto q ho w
  obtain ⟨u,hu⟩ := differential_divisible a h w
  refine ⟨u,?_,?_⟩
  · apply hx
    dsimp only
    rw [← map_smul,← hu,db,smul_zero]
  rw [diff_wedges,hu,(vectors q).smul] at hw
  exact funext fun i => hx' (congrFun hw i)

theorem quotient_regular {s : R} (hk : RingHom.ker q = Ideal.span {s})
    (hs : IsSMulRegular R s)
    (lift : ∀ z, form (q ∘ a) z = 0 → ∃ u, form a u = 0 ∧ (vectors q).map u = z)
    (t : R) (ht : s * t ∈ (form a).range) : t ∈ (form a).range := by
  obtain ⟨z,hz⟩ := ht
  have he : q s = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨u,hu,hq⟩ := lift ((vectors q).map z) (by
    rw [form_vectors,hz,map_mul,he,zero_mul])
  have hv (i) : s ∣ (z-u) i := by
    rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker,Pi.sub_apply,map_sub,sub_eq_zero]
    exact (congrFun hq i).symm
  choose v hv' using hv
  have hv'' : z - u = s • v := funext hv'
  refine ⟨v,hs ?_⟩
  dsimp only
  rw [← map_smul,← hv'',map_sub,hz,hu,sub_zero,smul_eq_mul]

end CyclicKoszul
end
