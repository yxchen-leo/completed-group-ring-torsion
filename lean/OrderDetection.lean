module

public import CountableAvoidance

/-!
# Detection of the order by a coefficient
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct
noncomputable section
variable {E A ι : Type} [CommRing E] [CommRing A]

theorem step1 {x y B C D F G H n v : E} (I : Ideal E)
    (h : n * (x * (B^2*F*G-D^2*C*H)) - v*((x*B)^2*G) ∈ I)
    (hH : ((x*D)^2*H) ∈ I) (ha : x*B-y*C ∈ I) (hb : x*D-y*F ∈ I) :
    ((x*B)^2*G)*(x*v-n*F) ∈ I ∧ ((x*B)^2*G)*(y*v-n*D) ∈ I := by
  constructor
  · convert I.sub_mem (I.mul_mem_left (-x) h) (I.mul_mem_left (n*C) hH) using 1
    ring
  · have h₁ := I.sub_mem (I.mul_mem_left (-y) h) (I.mul_mem_left (n*B) hH)
    have h₂ := I.sub_mem (I.mul_mem_left (n*x*D^2*H) ha) (I.mul_mem_left (n*x*B^2*G) hb)
    convert I.add_mem h₁ h₂ using 1
    ring

theorem extract {x y B C D F G H n : E}
    (hr : Canc (x*y) (trio ((x*D)^2*H) (x*B-y*C) (x*D-y*F)) ((x*B)^2*G))
    (ht : n * (x * (B^2*F*G-D^2*C*H)) ∈
      aug (trio ((x*D)^2*H) (x*B-y*C) (x*D-y*F)) ((x*B)^2*G)) :
    ∃ (v : E) (N : ℕ) (U V Q W Z P : E),
    (x*y)^N * (x*v-n*F) = U*(x*D-y*F) + V*(x*B-y*C) + Q*((x*D)^2*H) ∧
    (x*y)^N * (y*v-n*D) = W*(x*D-y*F) + Z*(x*B-y*C) + P*((x*D)^2*H) := by
  obtain ⟨v,hv⟩ := aug_split ht
  obtain ⟨hH,ha,hb⟩ := basic_trio ((x*D)^2*H) (x*B-y*C) (x*D-y*F)
  obtain ⟨h₁,h₂⟩ := step1 _ hv hH ha hb
  obtain ⟨n,hn⟩ := hr _ h₁
  obtain ⟨m,hm⟩ := hr _ h₂
  obtain ⟨U,V,Q,hq⟩ := cut3 (longer hn (Nat.le_add_right n m))
  obtain ⟨W,Z,P,hp⟩ := cut3 (longer hm (Nat.le_add_left m n))
  exact ⟨v,n+m,U,V,Q,W,Z,P,hq,hp⟩

theorem residue_off (μ : E →+* A) {x y v n D F a H U V Q W Z P : E} {N : ℕ}
    (ha : μ a = 0) (hH : μ H = 0)
    (hr : Canc (x*y) (aug (aug ⊥ H) a) (x*D-y*F))
    (h₁ : (x*y)^N * (x*v-n*F) = U*(x*D-y*F) + V*a + Q*H)
    (h₂ : (x*y)^N * (y*v-n*D) = W*(x*D-y*F) + Z*a + P*H) :
    ∃ k : ℕ, (μ x * μ y)^k * μ y * μ U -
      (μ x * μ y)^k * μ x * μ W = (μ x * μ y)^k * μ n * (μ x * μ y)^N := by
  let I := aug (aug (⊥ : Ideal E) H) a
  have hz : (x*D-y*F) * (y*U - x*W - n*(x*y)^N) ∈ I := by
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
  ∀ (N : ℕ) (u v : A), c*(x*y)^N ≠ y^(N+1)*u - x^(N+1)*v

theorem residue_gap {x y c U W : A} {N : ℕ} (g : Gap x y c)
    (hx : ∃ n : ℕ, y^N ∣ x^n * U)
    (hy : ∃ m : ℕ, x^N ∣ y^m * W)
    (hk : ∃ k : ℕ, (x*y)^k * y * U - (x*y)^k * x * W = (x*y)^k * c * (x*y)^N) :
    False := by
  obtain ⟨n,u,hu⟩ := hx
  obtain ⟨m,w,hw⟩ := hy
  obtain ⟨k,h⟩ := hk
  apply g (N+n+m+k) (x^(m+k)*u) (y^(n+k)*w)
  simp only [mul_pow,pow_add,pow_one] at h ⊢
  linear_combination -(x^n*y^n*x^m*y^m)*h +
    (x^m*x^k*y^n*y^m*y^k*y)*hu - (x^n*x^m*x^k*x*y^n*y^k)*hw

theorem balance_nonzero (μ : E →+* A) (x y B C D F G H n : E)
    (g : Gap (μ x) (μ y) (μ n))
    (ha : μ (x*B-y*C) = 0) (hd : μ (x*D) = 0)
    (hdn : ∀ n : ℕ, x^n ∣ x*D) (hfn : ∀ n : ℕ, y^n ∣ y*F)
    (h₁ : Canc (x*y) (trio ((x*D)^2*H) (x*B-y*C) (x*D-y*F)) ((x*B)^2*G))
    (h₂ : Canc (x*y) (aug (aug ⊥ ((x*D)^2*H)) (x*B-y*C)) (x*D-y*F))
    (h₃ : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (x*B-y*C)) (x*D-y*F))
    (h₄ : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (x*B-y*C)) (x*D-y*F)) :
    n * (x * (B^2*F*G-D^2*C*H)) ∉ aug (trio ((x*D)^2*H) (x*B-y*C) (x*D-y*F)) ((x*B)^2*G) := by
  intro ht
  obtain ⟨v,N,U,V,Q,W,Z,P,hx,hy⟩ := extract h₁ ht
  have hu : y^N ∣ ((x*D)^2*H) - x*D*H*(x*D-y*F) := by
    rw [show ((x*D)^2*H) - x*D*H*(x*D-y*F) = x*D*H*(y*F) by ring]
    exact dvd_mul_of_dvd_right (hfn N) _
  have hw : x^N ∣ ((x*D)^2*H) - 0*(x*D-y*F) := by
    rw [zero_mul,sub_zero,sq,mul_assoc]
    exact dvd_mul_of_dvd_left (hdn N) _
  have ht' := residue_off μ ha (by rw [map_mul,map_pow,hd,zero_pow (by decide),zero_mul]) h₂ hx hy
  rw [mul_comm x y] at hy
  exact residue_gap g (residue_axis μ hx hu (by rw [map_mul,hd,zero_mul]) ha (h₃ N))
    (residue_axis μ hy hw (map_zero _) ha (h₄ N)) ht'

theorem use_picks (μ : E →+* A) {x y : E} {r l K : ι → E} {a b c d : ι}
    (G H n : E) (hG : r a ^ 2 * G = K a) (hH : r c ^ 2 * H = K c)
    (hp : Picks x y r l K a b c d)
    (g : Gap (μ x) (μ y) (μ n))
    (hr : ∀ i, μ (r i) = 0) (hl : ∀ i, μ (l i) = 0)
    (hxr : ∀ i (n : ℕ), x^n ∣ r i) (hyl : ∀ i (n : ℕ), y^n ∣ l i)
    (B C D F : E) (e₁ : x*B = r a) (e₂ : y*C = l b) (e₃ : x*D = r c) (e₄ : y*F = l d) :
    n * (x * (B^2*F*G-D^2*C*H)) ∉ aug (trio (K c) (r a-l b) (r c-l d)) (K a) := by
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
  have ht := balance_nonzero μ x y B C D F G H n g
  rw [e₁,e₂,e₃,e₄,hG,hH] at ht
  exact ht (by rw [map_sub,hr,hl,sub_zero]) (hr c) (hxr c) (hyl d) hp.one hp.two h₃ h₄

noncomputable def vr (R : Type) [CommRing R] (b : Bool) : MvPowerSeries Bool R := MvPowerSeries.X b

theorem series_gap (R : Type) [CommRing R] (c : ℕ) (hc : (c : R) ≠ 0) :
    Gap (vr R false) (vr R true) (c : MvPowerSeries Bool R) := by
  intro n u v h
  let m : Bool →₀ ℕ := Finsupp.single false n + Finsupp.single true n
  have h₁ : MvPowerSeries.coeff m (vr R true ^ (n+1)*u) = 0 := by
    apply (MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (vr R true ^ (n+1)) u)) m
    simp [m]
  have h₂ : MvPowerSeries.coeff m (vr R false ^ (n+1)*v) = 0 := by
    apply (MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (vr R false ^ (n+1)) v)) m
    simp [m]
  have e := congrArg (MvPowerSeries.coeff m) h
  rw [map_sub,h₁,h₂,sub_zero, mul_pow, ← nsmul_eq_mul, map_nsmul] at e
  unfold vr at e
  rw [MvPowerSeries.X_pow_eq,MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial,one_mul,MvPowerSeries.coeff_monomial_same] at e
  exact hc (by simpa using e)

end

end AllOrders
