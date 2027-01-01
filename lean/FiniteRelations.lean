module

public import TorsionPlane

/-!
Finite determination of tensor relations and the general countable avoidance lemma.
The directed system is indexed by finite sets of vectors and coefficients.
-/

@[expose] public section

namespace FiniteRelations
open TensorProduct
variable {R M N W : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]

/-- A partial test only needs to respect additions and scalar multiplications
whose inputs and outputs have all been named. -/
def Respects (r : Finset R) (s : Finset N) (u : N → W) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s → u (x+y) = u x + u y) ∧
  (∀ c ∈ r, ∀ x ∈ s, c • x ∈ s → u (c • x) = c • u x)

theorem Respects.shrink {r r' : Finset R} {s s' : Finset N} {u : N → W}
    (h : Respects r s u) (hr : r' ⊆ r) (hs : s' ⊆ s) : Respects r' s' u :=
  ⟨fun x hx y hy he => h.1 x (hs hx) y (hs hy) (hs he),
   fun c hc x hx he => h.2 c (hr hc) x (hs hx) (hs he)⟩

variable (R M N W)
noncomputable def negligible : Submodule R ((N → W) → M ⊗[R] W) where
  carrier := {f | ∃ (r : Finset R) (s : Finset N), ∀ u, Respects r s u → f u = 0}
  zero_mem' := ⟨∅,∅,fun _ _ => rfl⟩
  add_mem' := by
    classical
    rintro f g ⟨r,s,h⟩ ⟨t,v,k⟩
    refine ⟨r ∪ t,s ∪ v,fun u hu => ?_⟩
    rw [Pi.add_apply,h u (hu.shrink Finset.subset_union_left Finset.subset_union_left),
      k u (hu.shrink Finset.subset_union_right Finset.subset_union_right),add_zero]
  smul_mem' := by
    rintro a f ⟨r,s,h⟩
    exact ⟨r,s,fun u hu => by rw [Pi.smul_apply,h u hu,smul_zero]⟩

/-- The universal tensor of all partially linear substitutions, modulo
vanishing at some finite stage of the directed system. -/
noncomputable def evaluate :
    M ⊗[R] N →ₗ[R] (((N → W) → M ⊗[R] W) ⧸ negligible R M N W) := by
  classical
  let Q := (negligible R M N W).mkQ
  refine TensorProduct.lift (LinearMap.mk₂ R (fun a b => Q (fun u => a ⊗ₜ[R] u b))
    ?_ ?_ ?_ ?_)
  · intro a b c
    rw [← map_add]
    exact congrArg Q (funext fun u => add_tmul a b (u c))
  · intro r a b
    rw [← map_smul]
    exact congrArg Q (funext fun u => smul_tmul' r a (u b))
  · intro a b c
    rw [← map_add]
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨∅,{b,c,b+c},fun u hu => by simp only [Pi.sub_apply,Pi.add_apply,
      hu.1 b (by simp) c (by simp) (by simp),tmul_add,sub_self]⟩
  · intro r a b
    rw [← map_smul]
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨{r},{b,r • b},fun u hu => by simp only [Pi.sub_apply,Pi.smul_apply,
      hu.2 r (by simp) b (by simp) (by simp),tmul_smul,sub_self]⟩

variable {R M N}

theorem evaluate_sum {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    evaluate R M N W (∑ i, a i ⊗ₜ[R] b i) =
      (negligible R M N W).mkQ (fun u => ∑ i, a i ⊗ₜ[R] u (b i)) := by
  rw [map_sum]
  have h : (fun u : N → W => ∑ i, a i ⊗ₜ[R] u (b i)) =
      ∑ i, fun u : N → W => a i ⊗ₜ[R] u (b i) := by
    ext u
    rw [Finset.sum_apply]
  rw [h,map_sum]
  rfl

/-- Every equality of finite tensor sums already holds under all
substitutions preserving a finite list of relations. No finiteness
or Noetherian assumption on the base or on the modules is used. -/
theorem finite_witness {n k : ℕ} (a : Fin n → M) (b : Fin n → N)
    (c : Fin k → M) (d : Fin k → N)
    (h : (∑ i, a i ⊗ₜ[R] b i) = ∑ i, c i ⊗ₜ[R] d i) :
    ∃ (r : Finset R) (s : Finset N), ∀ u : N → W, Respects r s u →
      (∑ i, a i ⊗ₜ[R] u (b i)) = ∑ i, c i ⊗ₜ[R] u (d i) := by
  have e := congrArg (evaluate R M N W) h
  rw [evaluate_sum,evaluate_sum] at e
  obtain ⟨r,s,h'⟩ := (Submodule.Quotient.eq (negligible R M N W)).mp e
  exact ⟨r,s,fun u hu => sub_eq_zero.mp (h' u hu)⟩

variable {W}
abbrev Pattern (R : Type) (m : ℕ) :=
  Finset R × Set (Fin m × Fin m × Fin m) × Finset (R × Fin m × Fin m)

noncomputable def pattern {m : ℕ} (r : Finset R) (b : Fin m → N) : Pattern R m := by
  classical
  exact (r, {t | b t.1 + b t.2.1 = b t.2.2},
    (r ×ˢ Finset.univ).filter (fun t => t.1 • b t.2.1 = b t.2.2))

theorem extend_pattern {s : Finset N} {m : ℕ} {r : Finset R}
    (v : Fin m → N) (h : Function.Injective v) (hs : ∀ x ∈ s, ∃ i, v i = x)
    (w : Fin m → W) (hw : pattern r v = pattern r w) :
    ∃ u : N → W, Respects r s u ∧ ∀ i, u (v i) = w i := by
  classical
  let u := Function.extend v w (fun _ => 0)
  have hu : ∀ i, u (v i) = w i := h.extend_apply _ _
  refine ⟨u,⟨?_,?_⟩,hu⟩
  · intro x hx y hy hz
    obtain ⟨i,rfl⟩ := hs x hx
    obtain ⟨j,rfl⟩ := hs y hy
    obtain ⟨k,hk⟩ := hs _ hz
    have he : (i,j,k) ∈ (pattern r v).2.1 := hk.symm
    rw [hw] at he
    rw [← hk,hu,hu,hu]
    exact Eq.symm he
  · intro c hc x hx hy
    obtain ⟨i,rfl⟩ := hs x hx
    obtain ⟨j,hj⟩ := hs _ hy
    have he : (c,i,j) ∈ (pattern r v).2.2 := by simp [pattern,hc,hj]
    rw [hw] at he
    rw [← hj,hu,hu]
    exact (Finset.mem_filter.mp he).2.symm

variable {A ι : Type} [CommRing A] [Algebra R A]
variable {n m : ℕ}
variable (R)

def block (f : ι → A) (j k : Fin n → Fin m) (r : Finset R) (σ : Pattern R m) : Set ι :=
  {u | ∃ (a : Fin n → A) (v : Fin m → A), pattern r v = σ ∧
    (∀ i, v (k i) = f u * v (j i)) ∧ (∑ i, a i ⊗ₜ[R] v (j i)) ≠ 0 ∧
    ∀ w : Fin m → A, pattern r w = σ →
      (∑ i, (f u * a i) ⊗ₜ[R] w (j i)) = ∑ i, a i ⊗ₜ[R] w (k i)}

abbrev L : A →+* A ⊗[R] A := Algebra.TensorProduct.includeLeftRingHom
abbrev H : A →+* A ⊗[R] A := (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom

theorem block_finite [IsNoetherianRing A] (f : ι → A)
    (hf : ∀ i j, i ≠ j → IsUnit (f i-f j))
    (j k : Fin n → Fin m) (r : Finset R) (σ : Pattern R m) :
    (block R f j k r σ).Finite := by
  classical
  let I := block R f j k r σ
  have h : ∀ u : I, ∃ (a : Fin n → A) (v : Fin m → A), pattern r v = σ ∧
      (∀ i, v (k i) = f u.val * v (j i)) ∧ (∑ i, a i ⊗ₜ[R] v (j i)) ≠ 0 ∧
      ∀ w : Fin m → A, pattern r w = σ →
        (∑ i, (f u.val * a i) ⊗ₜ[R] w (j i)) = ∑ i, a i ⊗ₜ[R] w (k i) := fun u => u.property
  choose a v hv using h
  let φ : I → (Fin n → A) → A ⊗[R] A := fun u b => ∑ i, b i ⊗ₜ[R] v u (j i)
  refine Set.finite_coe_iff.mp (PadicBalance.finite_eigen (L R) 1 a
    (fun u => L R (f u.val)) (fun u => H R (f u.val)) φ ?_ ?_ ?_ ?_ ?_)
  · intro u b c
    simp only [φ,Pi.add_apply,add_tmul,Finset.sum_add_distrib]
  · intro u c b
    change _ = (c ⊗ₜ[R] (1:A)) * _
    simp only [φ,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  · intro u t hne
    rw [← map_sub]
    exact ⟨0,((hf _ _ (fun he => hne (Subtype.ext he))).map _).dvd⟩
  · intro u t
    rw [sub_mul,sub_eq_zero]
    change ((1:A) ⊗ₜ[R] f u.val) * _ = (f t.val ⊗ₜ[R] (1:A)) * _
    simp only [φ,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    simpa only [(hv u).2.1] using ((hv t).2.2.2 (v u) (hv u).1).symm
  · intro u d
    rw [one_pow,one_mul]
    exact (hv u).2.2.1

/-- Countable avoidance with a general countable base. No flatness or
injectivity of the structure map of the algebra is required. -/
theorem countable_bad [Countable R] [IsNoetherianRing A] (f : ι → A)
    (hf : ∀ i j, i ≠ j → IsUnit (f i - f j)) :
    {i | ∃ z : A ⊗[R] A, z ≠ 0 ∧ (f i ⊗ₜ[R] (1:A) - (1:A) ⊗ₜ[R] f i) * z = 0}.Countable := by
  classical
  have hc : (⋃ (n : ℕ) (m : ℕ) (j : Fin n → Fin m) (k : Fin n → Fin m) (r : Finset R) (σ : Pattern R m),
      block R f j k r σ).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      (block_finite R f hf _ _ _ _).countable
  refine hc.mono ?_
  rintro i ⟨z,hz,h⟩
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  rw [sub_mul,sub_eq_zero] at h
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul] at h
  obtain ⟨r,s,hr⟩ := finite_witness (R := R) A (fun j => f i * a j) b a
    (fun j => f i * b j) h
  let t := s ∪ Finset.univ.image b ∪ Finset.univ.image (fun j => f i * b j)
  let v : Fin t.card → A := fun j => (t.equivFin.symm j).val
  have hv : Function.Injective v := Subtype.val_injective.comp t.equivFin.symm.injective
  have ho (x : A) (hx : x ∈ t) : ∃ j, v j = x :=
    ⟨t.equivFin ⟨x,hx⟩,by simp [v]⟩
  have hj (l) : ∃ j, v j = b l := ho _ (by simp [t])
  have hk (l) : ∃ j, v j = f i * b l := ho _ (by simp [t])
  choose j h₁ using hj
  choose k h₂ using hk
  refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨t.card,Set.mem_iUnion.mpr ⟨j,
    Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨pattern r v,
    a,v,rfl,fun l => by rw [h₁,h₂],by simpa only [h₁] using hz,?_⟩⟩⟩⟩⟩⟩
  intro w hw
  obtain ⟨u,hu,he⟩ := extend_pattern (s := s) v hv
    (fun x hx => ho x (by simp [t,hx])) w hw.symm
  simp only [← he,h₁,h₂]
  exact hr u hu

end FiniteRelations
