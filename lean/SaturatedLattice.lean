module

public import LatticeBasis
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
The p-saturation of a finitely generated subgroup without ambient
p-torsion is finite free if integral characters separate the original
generators and their combinations. Split restriction on the dual and
evaluate, then clear one common power of p.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open Module
variable (p : ℕ) {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →ₗ[ℤ] H)

def saturate : Submodule ℤ H where
  carrier := {x | ∃ n : ℕ, (p^n) • x ∈ φ.range}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨m+n,?_⟩
    rw [smul_add,pow_add]
    exact φ.range.add_mem (by rw [mul_comm,mul_smul];exact φ.range.toAddSubmonoid.nsmul_mem hx _)
      (by rw [mul_smul];exact φ.range.toAddSubmonoid.nsmul_mem hy _)
  smul_mem' := by
    rintro r x ⟨n,hx⟩
    exact ⟨n,by rw [smul_comm]; exact φ.range.smul_mem r hx⟩

theorem into_saturation (g : G) : φ g ∈ saturate p φ :=
  ⟨0,by simp⟩

theorem closed_saturation {x : H} (h : p • x ∈ saturate p φ) : x ∈ saturate p φ := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [pow_succ,mul_smul]; exact hn⟩

variable [Module.Finite ℤ G]

theorem finite_saturation
    (ht : ∀ n : ℕ, ∀ x : H, (p^n) • x = 0 → x = 0)
    (hs : ∀ g, g ≠ 0 → ∃ w : Dual ℤ H, w (φ g) ≠ 0) :
    Module.Finite ℤ (saturate p φ) ∧ Module.Free ℤ (saturate p φ) := by
  let R := φ.dualMap.range
  obtain ⟨s,he⟩ := φ.dualMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr φ.dualMap.surjective_rangeRestrict)
  let f : saturate p φ →ₗ[ℤ] Dual ℤ R :=
    s.dualMap.comp ((Dual.eval ℤ H).comp (saturate p φ).subtype)
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro x hx
    obtain ⟨n,g,hg⟩ := x.property
    suffices h : g = 0 by
      rw [h,map_zero] at hg
      exact Subtype.ext (ht n x.val hg.symm)
    by_contra hn
    obtain ⟨w,hw⟩ := hs g hn
    let a := φ.dualMap.rangeRestrict w
    have hh : s a x.val = 0 := DFunLike.congr_fun hx a
    have hh' : s a (φ g) = w (φ g) :=
      DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun he a)) g
    apply hw
    rw [← hh',hg,map_nsmul,hh,smul_zero]
  exact ⟨Module.Finite.of_injective f hi,
    Module.Free.of_equiv (LinearEquiv.ofInjective f hi).symm⟩

variable {ι : Type} [Fintype ι]

omit [Module.Finite ℤ G] in
theorem common_power (z : ι → saturate p φ) :
    ∃ u : ℕ, ∃ g : ι → G, ∀ i, φ (g i) = (p^u) • (z i).val := by
  classical
  choose n hn using fun i => (show ∃ m : ℕ, (p^m) • (z i).val ∈ φ.range from (z i).property)
  let u := Finset.univ.sup n
  have h (i : ι) : (p^u) • (z i).val ∈ φ.range := by
    have hi : n i ≤ u := Finset.le_sup (f := n) (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hi,pow_add,mul_smul]
    exact φ.range.toAddSubmonoid.nsmul_mem (hn i) _
  choose g hg using fun i => (LinearMap.mem_range.mp (h i))
  exact ⟨u,g,hg⟩

omit [Module.Finite ℤ G] in
theorem saturation_size (h : Function.Injective φ)
    (b : Basis ι ℤ G) {J : Type} [Fintype J] (z : Basis J ℤ (saturate p φ)) :
    Fintype.card ι ≤ Fintype.card J := by
  let _ := Module.Finite.of_basis z
  rw [← finrank_eq_card_basis b,← finrank_eq_card_basis z]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := φ.codRestrict (saturate p φ) (into_saturation p φ))
    (fun _ _ he => h (congrArg Subtype.val he))

end CurveDescent
end
