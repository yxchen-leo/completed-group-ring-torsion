module

public import LocalClearing
public import FlatCut
public import DiagonalFlat

/-!
Compatibility of quotient and localization for a regular sequence
with one specified initial relation. The target is the localization of
the actual quotient algebra.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open SeriesLocal DiagonalRegular RingTheory.Sequence
variable {R E T : Type} [CommRing R] [CommRing E] [CommRing T]
    (q : R →+* E) (ho : Function.Surjective q) {w : R} (hk : RingHom.ker q = Ideal.span {w})
    (x : R)

include ho hk in
theorem quotient_away [Algebra R T] [IsLocalization.Away x T]
    {l : List R} (h : IsWeaklyRegular T (List.map (algebraMap R T) (w::l))) :
    IsWeaklyRegular (Localization.Away (q x))
      (l.map ((algebraMap E (Localization.Away (q x))) ∘ q)) := by
  let j := algebraMap R T
  let J := Ideal.span {j w}
  let U := T ⧸ J
  let f := (Ideal.Quotient.mk J).comp j
  have hc : Chart f (Submonoid.powers x) (RingHom.ker q) := by
    rw [hk,← bot_sup_eq (Ideal.span {w})]
    exact (Chart.loc (Submonoid.powers x) T).quotient w
  have hl : RingHom.ker q ≤ RingHom.ker f := by
    rw [hk,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let r : E →+* U := RingHom.liftOfSurjective q ho ⟨f,hl⟩
  let : Algebra E U := r.toAlgebra
  have he (a : R) : algebraMap E U (q a) = f a :=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp q ho ⟨f,hl⟩) a
  have : IsLocalization.Away (q x) U := by
    apply IsLocalization.Away.mk
    · rw [he]
      exact (IsLocalization.Away.algebraMap_isUnit (S:=T) x).map (Ideal.Quotient.mk J)
    · intro s
      obtain ⟨_,⟨n,rfl⟩,a,ha⟩ := hc.numer s
      refine ⟨n,q a,?_⟩
      rw [he,he,← map_pow,mul_comm,ha]
    intro a b hab
    obtain ⟨a,rfl⟩ := ho a
    obtain ⟨b,rfl⟩ := ho b
    rw [he,he] at hab
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := hc.zero (a-b) (by rw [map_sub,hab,sub_self])
    rw [RingHom.mem_ker,map_mul,map_pow,map_sub,mul_sub,sub_eq_zero] at hn
    exact ⟨n,hn⟩
  let e := IsLocalization.algEquiv (Submonoid.powers (q x)) U (Localization.Away (q x))
  rw [List.map_cons] at h
  have hr := transfer e.toRingHom (RingHom.Flat.of_bijective e.bijective) (reduce_iff.mp h).2
  rw [List.map_map,List.map_map] at hr
  have ha (a : R) : e (f a) = algebraMap E _ (q a) := by rw [← he,e.commutes]
  exact (show e.toRingHom ∘ Ideal.Quotient.mk J ∘ j = algebraMap E _ ∘ q from funext ha) ▸ hr

end CyclicKoszul
end
