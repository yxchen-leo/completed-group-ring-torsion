module

public import KoszulBase

/-!
From the Koszul calculation on a thickened line to the degree-one
local generators. The argument first clears a denominator outside the
prime. It only needs arbitrarily large exponents.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul PlaneTensor Module
variable {R S I : Type} [CommRing R] [CommRing S]
local notation "U" => I → R
local notation "V" => I → S
local notation "L" => ⋀[R]^2 (I → R)
local notation "L'" => ⋀[S]^2 (I → S)

variable [Fintype I] [LinearOrder I] {a : I → R} {N : Submodule R (I → R)}
  {f : R →+* S} {M : Submonoid R}

/-- Degree-two chains whose divided boundary belongs to the chosen submodule. -/
def divisible (a : U) (g : R) (N : Submodule R U) : Submodule R L where
  carrier := {w | ∃ v ∈ N, differential (form a) w = g • v}
  zero_mem' := ⟨0,N.zero_mem,by rw [map_zero,smul_zero]⟩
  add_mem' := by
    rintro u v ⟨x,hx,he⟩ ⟨y,hy,ht⟩
    exact ⟨_,N.add_mem hx hy,by rw [map_add,he,ht,smul_add]⟩
  smul_mem' := by
    rintro r u ⟨x,hx,he⟩
    exact ⟨_,N.smul_mem r hx,by rw [map_smul,he,smul_comm]⟩

omit [LinearOrder I] in
theorem divisible_third (a : U) (g : R) (N : Submodule R U) : third (form a) ≤ divisible a g N :=
  fun w hw => ⟨0,N.zero_mem,by rw [cycle_of_third _ _ hw,smul_zero]⟩

omit [LinearOrder I] in
theorem divisible_mul (g : R) (hb : (differential (form a)).range ≤ N)
    (t : R) (ht : t ∈ Ideal.span {g}) (u : L) : t • u ∈ divisible a g N := by
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp ht
  exact ⟨_,N.smul_mem r (hb (LinearMap.mem_range_self _ u)),by rw [map_smul,mul_smul]⟩

theorem local_line (g : R) (hg : IsSMulRegular U g)
    (hb : (differential (form a)).range ≤ N)
    (chart : Chart f M (Ideal.span {g}))
    (hf : f g = 0)
    (Z : Submodule R U)
    (hl : square Z ≤ divisible a g N)
    (he : (differential (form (f ∘ a))).ker ≤
        third (form (f ∘ a)) ⊔ square ((vectors f).image Z))
    (z : U) (hz : g • z ∈ (differential (form a)).range) : z ∈ sat M N := by
  obtain ⟨w,hw⟩ := hz
  have hw' : (wedges f).map w ∈ (wedges f).image (divisible a g N) := by
    refine (show third (form (f ∘ a)) ⊔ square ((vectors f).image Z) ≤
      (wedges f).image (divisible a g N) from ?_) (he ?_)
    · exact sup_le ((third_image f a).trans
        ((wedges f).image_mono (divisible_third a g N)))
        ((square_image f Z).trans ((wedges f).image_mono hl))
    rw [LinearMap.mem_ker,diff_wedges,hw,(vectors f).smul,hf,zero_smul]
  obtain ⟨s,hs,v,hv,hv'⟩ := chart.wedge_descent (divisible_mul g hb) hw'
  exact ⟨s,hs,(hg (show g • s • z = g • v by
    rw [smul_comm,← hw,← map_smul,hv'])) ▸ hv⟩

omit [LinearOrder I] [Fintype I] in
theorem smaller_primes {P : Ideal R} [P.IsPrime] {w : R} {z : U}
    (h : ∀ (Q : Ideal R) [Q.IsPrime], Q ≤ P → w ∉ Q → z ∈ sat Q.primeCompl N) :
    ∃ (t : R) (_ : t ∉ P) (n : ℕ), w^n • t • z ∈ N := by
  have he : z ∈ sat (P.primeCompl ⊔ Submonoid.powers w) N := by
    apply local_test
    intro Q _ hQ
    apply h Q
    · intro a ha
      by_contra hn
      exact Set.disjoint_left.mp hQ ha
        (Submonoid.mem_sup.mpr ⟨a,hn,1,one_mem _,mul_one _⟩)
    exact fun hw => Set.disjoint_left.mp hQ hw
      (Submonoid.mem_sup.mpr ⟨1,one_mem _,w,Submonoid.mem_powers _,one_mul _⟩)
  obtain ⟨s,hs,he'⟩ := he
  obtain ⟨t,ht,_,⟨n,rfl⟩,rfl⟩ := Submonoid.mem_sup.mp hs
  exact ⟨t,ht,n,by rw [← mul_smul,mul_comm]; exact he'⟩

/-- The local calculation may use any presentation of the localized thickening.
The exponent need only range over a cofinal subset. -/
def LineBlocks (a : U) (N : Submodule R U) (M : Submonoid R) (w : R) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (Z : Submodule R U),
    Chart f M (Ideal.span {w^n}) ∧ f (w^n) = 0 ∧ square Z ≤ divisible a (w^n) N ∧
    (differential (form (f ∘ a))).ker ≤
      third (form (f ∘ a)) ⊔ square ((vectors f).image Z)

theorem line_generation (P : Ideal R) [P.IsPrime] (w : R) (hw : IsSMulRegular U w)
    (hb : (differential (form a)).range ≤ N)
    (h : LineBlocks a N P.primeCompl w)
    (z : U)
    (hoff : ∀ (Q : Ideal R) [Q.IsPrime], Q ≤ P → w ∉ Q →
       z ∈ sat Q.primeCompl (differential (form a)).range) :
    z ∈ sat P.primeCompl N := by
  obtain ⟨t,ht,m,hm⟩ := smaller_primes hoff
  obtain ⟨n,hn,S,inst,f,Z,hf,hg,hl,he⟩ := h m
  apply sat_sat (show t ∈ P.primeCompl from ht)
  refine local_line _ (hw.pow n) hb hf hg Z hl he _ ?_
  rw [← Nat.sub_add_cancel hn,pow_add,mul_smul]
  exact Submodule.smul_mem _ _ hm

end SeriesLocal
end
