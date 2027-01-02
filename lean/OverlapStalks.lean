module

public import PrincipalStalks
public import Mathlib.Tactic.Ring

/-!
Numerator-level gluing on two opens and surjectivity on their intersection.
-/

@[expose] public section
noncomputable section
namespace Support
variable {A R : Type} [CommRing A] [CommRing R]
namespace Points
variable [IsNoetherianRing A] {S : Points A} {g : A →+* R}
  {M : Type} [AddCommGroup M] [Module R M] {t : A}
variable {x y : A}

omit [IsNoetherianRing A] in
theorem On.mul (hx : S.On g M x) (y : A) : S.On g M (x*y) := by
  intro P hp hxy
  exact hx P hp fun hh => hxy (Ideal.mul_mem_right _ _ hh)

theorem On.glue (hx : S.On g M x) (hy : S.On g M y) (z : S.SumAt g M) :
    ∃ (i : ℕ) (u v : M), g x ^ i • v - g y ^ i • u = 0 ∧
      (∀ P : S.set, x ∉ P.val → S.germ g M P u = g x ^ i • z P) ∧
      (∀ P : S.set, y ∉ P.val → S.germ g M P v = g y ^ i • z P) := by
  obtain ⟨k,u,hu⟩ := hx.patch z ((sum_finite z).subset (fun _ hP => hP.2))
  obtain ⟨l,v,hv⟩ := hy.patch z ((sum_finite z).subset (fun _ hP => hP.2))
  have hd : ∀ P : S.set, x*y ∉ P.val →
      S.germ g M P (g x ^ k • v - g y ^ l • u) = 0 := by
    intro P hp
    rw [map_sub,map_smul,map_smul,hu P (fun h => hp (Ideal.mul_mem_right _ _ h)),
      hv P (fun h => hp (Ideal.mul_mem_left _ _ h)),smul_comm,sub_self]
  obtain ⟨j,hj⟩ := (hx.mul y).zero _ hd
  refine ⟨k+l+j, g x ^ (l+j) • u, g y ^ (k+j) • v, ?_, ?_, ?_⟩
  · rw [map_mul,smul_sub] at hj
    have h := congrArg (fun m => (g x ^ l * g y ^ k) • m) hj
    rw [smul_sub,smul_zero] at h
    simp only [← mul_smul, mul_pow, pow_add] at h ⊢
    convert h using 2 <;> ring_nf
  · intro P hp
    rw [map_smul,hu P hp,← mul_smul,← pow_add, show l+j+k=k+l+j by omega]
  · intro P hp
    rw [map_smul,hv P hp,← mul_smul,← pow_add, show k+j+l=k+l+j by omega]

/-- An overlap fraction w/(xy)^i comes from the first principal open.
The equality is already true at a later finite stage. -/
theorem On.overlap (hx : S.On g M x) (y : A) (i : ℕ) (w : M) :
    ∃ (r : ℕ) (a : M), (g x * g y) ^ r • w = g y ^ (i+r) • a := by
  classical
  let z (P : S.set) := if h : y ∉ P.val then S.dividePower g M P h i (S.germ g M P w)
    else 0
  have hf : {P : S.set | x ∉ P.val ∧ z P ≠ 0}.Finite := by
    refine (hx.finite w).subset fun P hp => ⟨hp.1, fun he => hp.2 ?_⟩
    simp [z, he]
  obtain ⟨k,a,ha⟩ := hx.patch z hf
  have he : ∀ P : S.set, x*y ∉ P.val →
      S.germ g M P (g x ^ k • w - g y ^ i • a) = 0 := by
    intro P hp
    have hy : y ∉ P.val := fun he => hp (Ideal.mul_mem_left _ _ he)
    rw [map_sub,map_smul,map_smul,ha P (fun e => hp (Ideal.mul_mem_right _ _ e)),
      smul_comm (g y ^ i),show z P = _ from dite_eq_left hy,S.times_divide,sub_self]
  obtain ⟨j,hj⟩ := (hx.mul y).zero _ he
  refine ⟨j+k,g x ^ j • a, ?_⟩
  rw [map_mul,smul_sub, sub_eq_zero] at hj
  have h := congrArg (fun m => g y ^ k • m) hj
  simp only [← mul_smul, mul_pow, pow_add] at h ⊢
  convert h using 1 <;> ring_nf

end Points
end Support
end
