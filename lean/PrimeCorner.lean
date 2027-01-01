module

public import PrimeChoice

/-!
# The corner over a nonreduced coefficient ring

Keep the coefficient t throughout denominator clearing. After taking the
diagonal, a coefficient in bidegree (N,N) detects t without cancelling it.
-/

@[expose] public section

namespace PrimeGrid
open PadicBalance (Canc aug aug_mem aug_split le_aug trio basic_trio cut2 cut3 longer residue_axis axis_transport)
variable {A E : Type} [CommRing A] [CommRing E]

theorem step1 {x y B C D F g k t v : E} (I : Ideal E)
    (h : t * x * (B^2*F*g-D^2*C*k) - v*((x*B)^2*g) ∈ I)
    (hH : ((x*D)^2*k) ∈ I) (ha : x*B-y*C ∈ I) (hb : x*D-y*F ∈ I) :
    ((x*B)^2*g)*(x*v-t*F) ∈ I ∧ ((x*B)^2*g)*(y*v-t*D) ∈ I := by
  constructor
  · convert I.sub_mem (I.mul_mem_left (-x) h) (I.mul_mem_left (t*C) hH) using 1
    ring
  · have h₁ := I.sub_mem (I.mul_mem_left (-y) h) (I.mul_mem_left (t*B) hH)
    have h₂ := I.sub_mem (I.mul_mem_left (t*x*D^2*k) ha) (I.mul_mem_left (t*x*B^2*g) hb)
    convert I.add_mem h₁ h₂ using 1
    ring

theorem extract {x y B C D F g k t : E}
    (hr : Canc (x*y) (trio ((x*D)^2*k) (x*B-y*C) (x*D-y*F)) ((x*B)^2*g))
    (ht : t * x * (B^2*F*g-D^2*C*k) ∈
      aug (trio ((x*D)^2*k) (x*B-y*C) (x*D-y*F)) ((x*B)^2*g)) :
    ∃ (v : E) (N : ℕ) (U V Q W Z P : E),
    (x*y)^N * (x*v-t*F) = U*(x*D-y*F) + V*(x*B-y*C) + Q*((x*D)^2*k) ∧
    (x*y)^N * (y*v-t*D) = W*(x*D-y*F) + Z*(x*B-y*C) + P*((x*D)^2*k) := by
  obtain ⟨v,hv⟩ := aug_split ht
  obtain ⟨hH,ha,hb⟩ := basic_trio ((x*D)^2*k) (x*B-y*C) (x*D-y*F)
  obtain ⟨h₁,h₂⟩ := step1 _ hv hH ha hb
  obtain ⟨n,hn⟩ := hr _ h₁
  obtain ⟨m,hm⟩ := hr _ h₂
  obtain ⟨U,V,Q,hq⟩ := cut3 (longer hn (Nat.le_add_right n m))
  obtain ⟨W,Z,P,hp⟩ := cut3 (longer hm (Nat.le_add_left m n))
  exact ⟨v,n+m,U,V,Q,W,Z,P,hq,hp⟩

theorem residue_off (μ : E →+* A) {x y v D F c a H U V Q W Z P : E} {N : ℕ}
    (ha : μ a = 0) (hH : μ H = 0)
    (hr : Canc (x*y) (aug (aug ⊥ H) a) (x*D-y*F))
    (h₁ : (x*y)^N * (x*v-c*F) = U*(x*D-y*F) + V*a + Q*H)
    (h₂ : (x*y)^N * (y*v-c*D) = W*(x*D-y*F) + Z*a + P*H) :
    ∃ k : ℕ, (μ x * μ y)^k * μ y * μ U -
      (μ x * μ y)^k * μ x * μ W = (μ x * μ y)^k * (μ x * μ y)^N * μ c := by
  let I := aug (aug (⊥ : Ideal E) H) a
  have hz : (x*D-y*F) * (y*U - x*W - (x*y)^N*c) ∈ I := by
    have hj := I.add_mem (I.mul_mem_left (x*Z-y*V) (aug_mem _ a))
      (I.mul_mem_left (x*P-y*Q) (le_aug _ _ (aug_mem _ _)))
    convert hj using 1
    linear_combination x*h₂ - y*h₁
  obtain ⟨k,hk⟩ := hr _ hz
  obtain ⟨s,t,ht⟩ := cut2 hk
  have he := congrArg μ ht
  simp only [map_mul,map_pow,map_sub,map_add,ha,hH,mul_zero,add_zero] at he
  exact ⟨k,by linear_combination he⟩

def Gap (x y c : A) : Prop :=
  ∀ (N : ℕ) (u v : A), (x*y)^N*c ≠ y^(N+1)*u - x^(N+1)*v

theorem residue_gap {x y c U W : A} {N : ℕ} (g : Gap x y c)
    (hx : ∃ n : ℕ, y^N ∣ x^n * U)
    (hy : ∃ m : ℕ, x^N ∣ y^m * W)
    (hk : ∃ k : ℕ, (x*y)^k * y * U - (x*y)^k * x * W = (x*y)^k * (x*y)^N*c) :
    False := by
  obtain ⟨n,u,hu⟩ := hx
  obtain ⟨m,w,hw⟩ := hy
  obtain ⟨k,h⟩ := hk
  apply g (N+n+m+k) (x^(m+k)*u) (y^(n+k)*w)
  simp only [mul_pow,pow_add,pow_one] at h ⊢
  linear_combination -(x^n*y^n*x^m*y^m)*h +
    (x^m*x^k*y^n*y^m*y^k*y)*hu - (x^n*x^m*x^k*x*y^n*y^k)*hw

theorem balance_nonzero (μ : E →+* A) (x y B C D F u v t : E)
    (g : Gap (μ x) (μ y) (μ t))
    (ha : μ (x*B-y*C) = 0) (hd : μ (x*D) = 0)
    (hdn : ∀ n : ℕ, x^n ∣ x*D) (hfn : ∀ n : ℕ, y^n ∣ y*F)
    (h₁ : Canc (x*y) (trio ((x*D)^2*v) (x*B-y*C) (x*D-y*F)) ((x*B)^2*u))
    (h₂ : Canc (x*y) (aug (aug ⊥ ((x*D)^2*v)) (x*B-y*C)) (x*D-y*F))
    (h₃ : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (x*B-y*C)) (x*D-y*F))
    (h₄ : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (x*B-y*C)) (x*D-y*F)) :
    t * x * (B^2*F*u-D^2*C*v) ∉ aug (trio ((x*D)^2*v) (x*B-y*C) (x*D-y*F)) ((x*B)^2*u) := by
  intro ht
  obtain ⟨w,N,U,V,Q,W,Z,P,hx,hy⟩ := extract h₁ ht
  have hu : y^N ∣ ((x*D)^2*v) - x*D*v*(x*D-y*F) := by
    rw [show ((x*D)^2*v) - x*D*v*(x*D-y*F) = x*D*v*(y*F) by ring]
    exact dvd_mul_of_dvd_right (hfn N) _
  have hw : x^N ∣ ((x*D)^2*v) - 0*(x*D-y*F) := by
    rw [zero_mul,sub_zero,sq,mul_assoc]
    exact dvd_mul_of_dvd_left (hdn N) _
  have ht' := residue_off μ ha (by rw [map_mul,map_pow,hd,zero_pow (by decide),zero_mul]) h₂ hx hy
  rw [mul_comm x y] at hy
  exact residue_gap g (residue_axis μ hx hu (by rw [map_mul,hd,zero_mul]) ha (h₃ N))
    (residue_axis μ hy hw (map_zero _) ha (h₄ N)) ht'

theorem use_picks (μ : E →+* A) {x y : E} {r l H : ι → E} {a b c d : ι}
    (hp : Picks x y r l H a b c d)
    (u v t : E) (g : Gap (μ x) (μ y) (μ t))
    (hu : (r a)^2*u = H a) (hv : (r c)^2*v = H c)
    (hr : ∀ i, μ (r i) = 0) (hl : ∀ i, μ (l i) = 0)
    (hxr : ∀ i (n : ℕ), x^n ∣ r i) (hyl : ∀ i (n : ℕ), y^n ∣ l i)
    (B C D F : E) (e₁ : x*B = r a) (e₂ : y*C = l b) (e₃ : x*D = r c) (e₄ : y*F = l d) :
    t * x * (B^2*F*u-D^2*C*v) ∉ aug (trio (H c) (r a-l b) (r c-l d)) (H a) := by
  have h₃ : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (r a-l b)) (r c-l d) := by
    intro n
    apply axis_transport n _ _ (hp.hor n)
    · simpa using hyl b n
    · simpa using hyl d n
  have h₄ : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (r a-l b)) (r c-l d) := by
    intro n
    apply axis_transport n _ _ (hp.ver n)
    · simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr (hxr a n)
    · simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr (hxr c n)
  have ht := balance_nonzero μ x y B C D F u v t g
  rw [e₁,e₂,e₃,e₄,hu,hv] at ht
  exact ht (by rw [map_sub,hr,hl,sub_zero]) (hr c) (hxr c) (hyl d) hp.one hp.two h₃ h₄

variable {K : Type} [CommRing K]
noncomputable def vr (b : Bool) : (Series K) := MvPowerSeries.X b

theorem series_gap (c : ℕ) (hc : (c : K) ≠ 0) :
    Gap (vr (K := K) false) (vr true) (c : Series K) := by
  intro n u v h
  let m : Bool →₀ ℕ := Finsupp.single false n + Finsupp.single true n
  have h₁ : MvPowerSeries.coeff m (vr true ^ (n+1)*u) = 0 := by
    apply (MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (vr true ^ (n+1)) u)) m
    simp [m]
  have h₂ : MvPowerSeries.coeff m (vr false ^ (n+1)*v) = 0 := by
    apply (MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (vr false ^ (n+1)) v)) m
    simp [m]
  have e := congrArg (MvPowerSeries.coeff m) h
  rw [map_sub,h₁,h₂,sub_zero,mul_pow] at e
  unfold vr at e
  rw [MvPowerSeries.X_pow_eq,MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial,one_mul,mul_comm _ (c : Series K),← nsmul_eq_mul,map_nsmul,MvPowerSeries.coeff_monomial_same,
    nsmul_eq_mul,mul_one] at e
  exact hc e

end PrimeGrid
