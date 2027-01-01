module

public import TensorUniversal

/-!
The algebraic decomposition and transfer maps from finite coset data.
The first and second rings need not be commutative.
-/

@[expose] public section

namespace CosetTensor
open TensorProduct TensorBalance
variable {D A B C S I J : Type} [CommRing D] [Ring A] [Ring B] [Ring C] [Ring S]
  [Algebra D A] [Algebra D B] [Algebra D C] [Algebra D S]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A right coset basis of S over C, represented inside B, and an independent
left-module basis on the second copy. The coefficient matrix expresses right
multiplication by an element of B in the first basis. -/
structure Cosets (σ : A →ₐ[D] C) (τ : B →ₐ[D] S) (I J : Type)
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  incl : C →ₐ[D] S
  sub : A →ₐ[D] B
  comm : ∀ a, incl (σ a) = τ (sub a)
  t : I → B
  i₀ : I
  one : t i₀ = 1
  u : J → S
  l : I → S →+ C
  r : J → S →+ C
  unit : ∀ i x, l i (incl x) = if i = i₀ then x else 0
  left : ∀ j k y, r j (incl y * u k) = if j = k then y else 0
  sumL : ∀ x, (∑ i, incl (l i x) * τ (t i)) = x
  sumR : ∀ x, (∑ j, incl (r j x) * u j) = x
  linear : ∀ j a y, r j (incl (σ a) * y) = σ a * r j y
  matrix : ∀ b, ∃ m : I → I → A,
    (∀ i, t i * b = ∑ k, sub (m i k) * t k) ∧
    ∀ x k, l k (x * τ b) = ∑ i, l i x * σ (m i k)

variable {σ : A →ₐ[D] C} {τ : B →ₐ[D] S}

abbrev Space (σ : A →ₐ[D] C) := (C ⊗[D] C) ⧸ relations D A C σ

noncomputable def pair (σ : A →ₐ[D] C) (x y : C) : Space σ :=
  (relations D A C σ).mkQ (x ⊗ₜ[D] y)

theorem balance (σ : A →ₐ[D] C) (x y : C) (a : A) :
    pair σ (x * σ a) y = pair σ x (σ a * y) :=
  (presentation D A C σ).2.2.1 x y a

variable {X : Type} [AddCommGroup X]

theorem descend (σ : A →ₐ[D] C) (f : C → C → X)
    (ha : ∀ a b c, f (a+b) c = f a c + f b c)
    (hb : ∀ a b c, f a (b+c) = f a b + f a c)
    (hc : ∀ a b r, f (a * σ r) b = f a (σ r * b)) :
    ∃! F : Space σ →+ X, ∀ a b, F (pair σ a b) = f a b := by
  let g : C →+ C →+ X := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (f x) (hb x))
    (fun a b => AddMonoidHom.ext (ha a b))
  exact lift_unique D A C σ g hc

theorem on_pairs {F G : Space σ →+ X} (h : ∀ a b, F (pair σ a b) = G (pair σ a b)) :
    F = G := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨t,rfl⟩ := (relations D A C σ).mkQ_surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

variable (c : Cosets σ τ I J)

noncomputable def component (x y : S) (j : J) : Space σ :=
  ∑ i, pair σ (c.l i x) (c.r j (τ (c.t i) * y))

theorem component_balance (x y : S) (b : B) :
    component c (x * τ b) y = component c x (τ b * y) := by
  obtain ⟨m,h₁,h₂⟩ := c.matrix b
  funext j
  have hr (i : I) : c.r j (τ (c.t i) * (τ b * y)) =
      ∑ k, σ (m i k) * c.r j (τ (c.t k) * y) := by
    rw [← mul_assoc,← map_mul,h₁,map_sum,Finset.sum_mul,map_sum]
    simp only [map_mul,← c.comm,mul_assoc,c.linear]
  unfold component
  simp only [hr,h₂]
  have hx (a : C) (v : I → C) : pair σ a (∑ i, v i) = ∑ i, pair σ a (v i) := by
    simp only [pair,tmul_sum,map_sum]
  have hy (v : I → C) (a : C) : pair σ (∑ i, v i) a = ∑ i, pair σ (v i) a := by
    simp only [pair,sum_tmul,map_sum]
  simp_rw [hx,hy,balance]
  rw [Finset.sum_comm]

include c in
theorem decompose : Nonempty (Space τ ≃+ (J → Space σ)) := by
  have ha (x y z : S) : component c (x+y) z = component c x z + component c y z := by
    funext j
    simp only [component,pair,map_add,add_tmul,Finset.sum_add_distrib,Pi.add_apply]
  have hb (x y z : S) : component c x (y+z) = component c x y + component c x z := by
    funext j
    simp only [component,pair,mul_add,map_add,tmul_add,Finset.sum_add_distrib,Pi.add_apply]
  obtain ⟨F,hF,_⟩ := descend τ (component c) ha hb (component_balance c)
  have h (j : J) : ∃ g : Space σ →+ Space τ, ∀ a b,
      g (pair σ a b) = pair τ (c.incl a) (c.incl b * c.u j) := by
    refine (descend σ (fun a b => pair τ (c.incl a) (c.incl b * c.u j)) ?_ ?_ ?_).exists
    · intros; simp only [pair,map_add,add_tmul]
    · intros; simp only [pair,map_add,tmul_add,add_mul]
    · intro a b r
      simp only [map_mul,c.comm,balance,mul_assoc]
  choose g hg using h
  let G : (J → Space σ) →+ Space τ :=
    AddMonoidHom.mk' (fun v => ∑ j, g j (v j))
      (fun v w => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])
  have hGF : G.comp F = AddMonoidHom.id _ := by
    apply on_pairs
    intro x y
    rw [AddMonoidHom.comp_apply,hF,AddMonoidHom.id_apply]
    change (∑ j, g j (component c x y j)) = _
    simp only [component,map_sum,hg]
    rw [Finset.sum_comm]
    have hp (a : C) (z : S) :
        (∑ j, pair τ (c.incl a) (c.incl (c.r j z) * c.u j)) = pair τ (c.incl a) z := by
      simp only [pair,← map_sum,← tmul_sum,c.sumR]
    simp_rw [hp,← balance]
    simp only [pair,← map_sum,← sum_tmul,c.sumL]
  let single (j : J) : Space σ →+ (J → Space σ) :=
    AddMonoidHom.mk' (fun x k => if k = j then x else 0)
      (fun x y => by funext k; by_cases h : k = j <;> simp [h])
  have hFg (j : J) : F.comp (g j) = single j := by
    apply on_pairs
    intro a b
    rw [AddMonoidHom.comp_apply,hg,hF]
    funext k
    simp only [component,c.unit]
    rw [Finset.sum_eq_single c.i₀]
    · by_cases e : k = j <;> simp [c.one,c.left,single,pair,e]
    · intro i _ hi
      simp [hi,pair]
    · simp
  have hFG (v) : F (G v) = v := by
    change F (∑ j, g j (v j)) = _
    rw [map_sum]
    simp_rw [← AddMonoidHom.comp_apply F,hFg]
    funext i
    simp [Finset.sum_apply,single]
  exact ⟨{ toFun := F, invFun := G, left_inv := fun x => DFunLike.congr_fun hGF x,
           right_inv := hFG, map_add' := map_add F }⟩


omit [DecidableEq I] in

/-- The two matrix identities are expansion in a coset basis and its dual.
No normality or commutativity of the subgroup algebra is assumed. -/
theorem transfer (σ₀ : A →ₐ[D] S) (τ : B →ₐ[D] S)
    (sub : A →ₐ[D] B) (comm : ∀ a, σ₀ a = τ (sub a))
    (u v : I → S) (inv : ∀ i, v i * u i = 1)
    (ht : ∀ i, ∃ b, v i = τ b)
    (hm : ∀ b, ∃ m : I → I → A,
      (∀ i, τ b * v i = ∑ k, v k * σ₀ (m k i)) ∧
      ∀ k, u k * τ b = ∑ i, σ₀ (m k i) * u i) :
    ∃ (π : Space σ₀ →+ Space τ) (T : Space τ →+ Space σ₀),
      (∀ a b, T (pair τ a b) = ∑ i, pair σ₀ (a * v i) (u i * b)) ∧
      ∀ z, π (T z) = Fintype.card I • z := by
  obtain ⟨π,hπ,_⟩ := descend σ₀ (pair τ)
    (fun _ _ _ => by simp only [pair,add_tmul,map_add])
    (fun _ _ _ => by simp only [pair,tmul_add,map_add])
    (fun a b c => by rw [comm,balance])
  let t (a b : S) := ∑ i, pair σ₀ (a * v i) (u i * b)
  have ht₁ (a b c : S) : t (a+b) c = t a c + t b c := by
    simp only [t,pair,add_mul,add_tmul,map_add,Finset.sum_add_distrib]
  have ht₂ (a b c : S) : t a (b+c) = t a b + t a c := by
    simp only [t,pair,mul_add,tmul_add,map_add,Finset.sum_add_distrib]
  have ht₃ (a b : S) (g : B) : t (a * τ g) b = t a (τ g * b) := by
    obtain ⟨m,hl,hr⟩ := hm g
    have e (k i) : pair σ₀ (a * (v k * σ₀ (m k i))) (u i * b) =
        pair σ₀ (a * v k) (σ₀ (m k i) * u i * b) := by
      rw [← mul_assoc,balance,mul_assoc]
    unfold t
    simp_rw [mul_assoc a (τ g),← mul_assoc (u _) (τ g),hl,hr,Finset.mul_sum,Finset.sum_mul]
    have hx (x : S) (y : I → S) : pair σ₀ x (∑ i, y i) = ∑ i, pair σ₀ x (y i) := by
      simp only [pair,tmul_sum,map_sum]
    have hy (x : I → S) (y : S) : pair σ₀ (∑ i, x i) y = ∑ i, pair σ₀ (x i) y := by
      simp only [pair,sum_tmul,map_sum]
    simp_rw [hx,hy,e]
    rw [Finset.sum_comm]
  obtain ⟨T,hT,_⟩ := descend τ t ht₁ ht₂ ht₃
  refine ⟨π,T,hT,?_⟩
  have h : π.comp T = Fintype.card I • AddMonoidHom.id (Space τ) := by
    apply on_pairs
    intro a b
    have he (i) : pair τ (a * v i) (u i * b) = pair τ a b := by
      obtain ⟨c,hc⟩ := ht i
      rw [hc,balance,← hc,← mul_assoc,inv,one_mul]
    simp only [AddMonoidHom.comp_apply,hT,t,map_sum,hπ,he,Finset.sum_const,
      Finset.card_univ,AddMonoidHom.smul_apply,AddMonoidHom.id_apply]
  exact fun z => DFunLike.congr_fun h z

end CosetTensor
