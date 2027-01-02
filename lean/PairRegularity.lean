module

public import ThickDiagonal
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.LinearCombination

/-!
Regularity for a change of support. A contained regular pair gives
middle exactness. Nakayama lifts this exactness from the special fiber
and also removes the possible first annihilator.
-/

@[expose] public section

noncomputable section
namespace Support
open RingTheory.Sequence

variable {R S : Type} [CommRing R] [CommRing S] {x y f h : R}

theorem middle_inside (hr : IsWeaklyRegular R [x,y])
    (hx : x ∈ Ideal.span {f,h}) (hy : y ∈ Ideal.span {f,h}) :
    Middle R f h := by
  obtain ⟨hi,hm⟩ := regular_iff.mp hr
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨c,d,rfl⟩ := Ideal.mem_span_pair.mp hy
  intro u v hu
  change f * v = h * u at hu
  obtain ⟨t,ht,_⟩ := hm (a*u + b*v) (c*u + d*v) (by
    simp only [smul_eq_mul]; linear_combination (a*d-b*c) * hu)
  refine ⟨t,hi ?_,hi ?_⟩
  · simp only [smul_eq_mul] at ht ⊢
    linear_combination f * ht - b * hu
  simp only [smul_eq_mul] at ht ⊢
  linear_combination h * ht + a * hu

theorem regular_of_middle [IsNoetherianRing R] (hm : Middle R f h)
    (hh : h ∈ (⊥ : Ideal R).jacobson) : IsWeaklyRegular R [f,h] := by
  refine regular_iff.mpr ⟨?_,hm⟩
  let N := (LinearMap.mulLeft R f).ker
  have hz : N = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {h}) N
      (IsNoetherian.noetherian _) ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hh)
    intro x hx
    obtain ⟨t,ht,ht'⟩ := hm 0 x ((show f • x = 0 from hx).trans (smul_zero _).symm)
    rw [ht']
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) ht.symm
  exact LinearMap.ker_eq_bot.mp hz

theorem middle_lift [IsNoetherianRing R] (ρ : R →+* S) (onto : Function.Surjective ρ)
    {q : R} (ker : RingHom.ker ρ = Ideal.span {q}) (hq : IsSMulRegular R q)
    (hj : q ∈ (⊥ : Ideal R).jacobson) (hm : Middle S (ρ f) (ρ h)) :
    Middle R f h := by
  let N := ((LinearMap.mulLeft R f).comp (LinearMap.snd R R R) -
    (LinearMap.mulLeft R h).comp (LinearMap.fst R R R)).ker
  let L := ((LinearMap.mulLeft R f).prod (LinearMap.mulLeft R h)).range
  suffices hs : N ≤ L by
    intro u v huv
    obtain ⟨z,hz⟩ := hs (show (u,v) ∈ N from sub_eq_zero.mpr huv)
    exact ⟨z,congrArg Prod.fst hz.symm,congrArg Prod.snd hz.symm⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    ((Ideal.span_singleton_le_iff_mem _).mpr hj) ?_
  rintro ⟨u,v⟩ (he : f*v - h*u = 0)
  obtain ⟨z,hz,hz'⟩ := hm (ρ u) (ρ v) (by
    simp only [smul_eq_mul,← map_mul,sub_eq_zero.mp he])
  obtain ⟨t,rfl⟩ := onto z
  have hi {b c : R} (hc : ρ b = ρ c • ρ t) : q ∣ b - c*t := by
    rw [← Ideal.mem_span_singleton,← ker,RingHom.mem_ker,map_sub,map_mul,sub_eq_zero]
    exact hc
  obtain ⟨a,ha⟩ := hi hz
  obtain ⟨b,hb⟩ := hi hz'
  have ht : (a,b) ∈ N := by
    change f*b - h*a = 0
    apply hq
    simp only [smul_eq_mul]
    linear_combination he + h*ha - f*hb
  refine Submodule.mem_sup.mpr ⟨(f*t,h*t),⟨t,rfl⟩,q • (a,b),
    Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) ht,?_⟩
  exact Prod.ext (by simp; linear_combination -ha) (by simp; linear_combination -hb)

theorem cc_jacobson {B : Type} [CommRing B] {z : MvPowerSeries Bool B}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    z ∈ (⊥ : Ideal (MvPowerSeries Bool B)).jacobson := by
  refine Ideal.mem_jacobson_iff.mpr fun t => ?_
  have hu : IsUnit (t*z+1) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_add,map_mul,hz,mul_zero,zero_add,map_one]; exact isUnit_one)
  refine ⟨↑hu.unit⁻¹,?_⟩
  rw [Ideal.mem_bot,sub_eq_zero, mul_assoc]
  simpa only [mul_add,mul_one] using
    (show ↑hu.unit⁻¹ * (t*z+1) = (1 : MvPowerSeries Bool B) from Units.inv_mul hu.unit)

theorem middle_coordinates {B : Type} [CommRing B] {u v : MvPowerSeries Bool B}
    {m n : ℕ} (hx : MvPowerSeries.X false ^ m ∈ Ideal.span {u,v})
    (hy : MvPowerSeries.X true ^ n ∈ Ideal.span {u,v}) :
    Middle (MvPowerSeries Bool B) u v :=
  middle_inside (coord_regular Bool.false_ne_true m n) hx hy

end Support
end
