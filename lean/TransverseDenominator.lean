module

public import PrincipalStalks

/-!
A numerator at a single supported point can use only a power of the
chosen transverse parameter. Both exponents can be taken positive.
-/

@[expose] public section
noncomputable section
namespace Support
variable {A R : Type} [CommRing A] [CommRing R]
namespace Points
variable [IsNoetherianRing A] {S : Points A} {g : A →+* R}
  {M : Type} [AddCommGroup M] [Module R M] {t : A}

variable {P : S.set} {x : A}

omit [IsNoetherianRing A] in
/-- Replace a denominator avoiding the point by a power of a fixed transverse
parameter, for a class killed by a power of the equation of the point. -/
theorem On.denominator (H : S.On g M t)
    (hx : ∀ Q : S.set, x ∈ Q.val → Q = P)
    (z : S.Stalk g M P) {n : ℕ} (hz : g x ^ n • z = 0) {d : A} (hd : d ∉ P.val) :
    ∃ (k : ℕ) (c : A), g t ^ (k+1) • z = g c • g d • z := by
  obtain ⟨s,hs,m,hm⟩ := S.fraction g P z
  let J := annih g (S.Stalk g M P) z
  have hr : t ∈ (J ⊔ Ideal.span {d}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    by_contra hn
    have hle := (sup_le_iff.mp hQ.1).1
    have ha : annih g M m ≤ J := by
      intro u hu
      change g u • z = 0
      apply S.cancel g P hs
      dsimp only
      rw [smul_comm,hm,← map_smul,show g u • m = 0 from hu,map_zero,smul_zero]
    let V : S.set := ⟨Q,H Q hQ.2 hn m (ha.trans hle)⟩
    have hv : V = P := hx V (hQ.2.mem_of_pow_mem n (hle (show x^n ∈ J from by
      change g (x^n) • z = 0;rw [map_pow,hz])))
    apply hd
    rw [← hv]
    exact (sup_le_iff.mp hQ.1).2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hr
  obtain ⟨b,hb,u,hu,he⟩ := Submodule.mem_sup.mp hk
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hu
  refine ⟨k,t*c,?_⟩
  rw [pow_succ',mul_smul,← map_pow,← he,map_add,add_smul,show g b • z = 0 from hb,
    zero_add,map_mul,map_mul,mul_smul,mul_smul]

theorem On.local_surjection (H : S.On g M t) (ht : t ∉ P.val) (hp : x ∈ P.val)
    (hx : ∀ Q : S.set, x ∈ Q.val → Q = P) (z : S.Stalk g M P)
    (V : ℕ → Set M) (hV : ∀ n u, u ∈ V n → ∀ a : R, a • u ∈ V n)
    (hl : ∀ (n : ℕ) (m : M), g x ^ n • m = 0 → ∃ s ∉ P.val, g s • m ∈ V n) :
    ∃ n k : ℕ, ∃ u ∈ V (n+1), S.germ g M P u = g t ^ (k+1) • z := by
  obtain ⟨s,hs,m,hm⟩ := S.fraction g P z
  obtain ⟨n,hn⟩ := H.torsion m P ht hp
  have hz : g x ^ n • z = 0 := by
    apply S.cancel g P hs
    dsimp only
    rw [smul_comm,hm,hn,smul_zero]
  rw [← map_smul,S.germ_eq_zero] at hn
  obtain ⟨a,ha,he⟩ := hn
  obtain ⟨d,hd,hd'⟩ := hl (n+1) (g a • m) (by
    rw [pow_succ',mul_smul,smul_comm (g x ^ n),he,smul_zero])
  have hP := S.prime _ P.property
  obtain ⟨k,c,hc⟩ := H.denominator hx z hz (hP.mul_notMem hd (hP.mul_notMem ha hs))
  refine ⟨n,k,_,hV _ _ hd' (g c),?_⟩
  rw [map_smul,map_smul,map_smul,← hm,hc,map_mul,map_mul,mul_smul,mul_smul]

end Points
end Support
end
