module

public import PlaneOverlap

/-!
The two first-homology tests reduce to primes on the punctured
special fiber at which at least two independent directions are lost.
The reduction uses the actual projection and coefficient maps.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra SeriesLocal PlaneKoszul Module RingBalance
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] {I G : Type} [Group G]
  (χ : G →* MvPowerSeries Bool (PadicInt p)) (b : Bool ⊕ I → G)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "E" => Both Bool (PadicInt p)
local notation "R" => Full (ZMod p)
local notation "J" => Bool ⊕ I
local notation "d" => form (tailRel (PadicInt p) χ b)
local notation "r" => DiagonalRegular.ratio (ZMod p) (reduced p χ) ∘ b
local notation "X₀" => first (PadicInt p) Bool (X false)
local notation "Y₀" => first (PadicInt p) Bool (X true)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 82000
set_option maxHeartbeats 650000

def pulled (N : Submodule E (I → E)) : Submodule R (J → R) where
  carrier := {z | (Axes.forget (project k)).map z ∈ (vectors (modBoth p)).image N}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero];exact Submodule.zero_mem _
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq,map_add]
    exact Submodule.add_mem _ hu hv
  smul_mem' := by
    intro s z hz
    simp only [Set.mem_ofPred_eq,Extend.smul]
    exact Submodule.smul_mem _ _ hz

theorem pulled_iff {N : Submodule E (I → E)} {z : J → R} :
    z ∈ pulled p N ↔ (Axes.forget (project k)).map z ∈ (vectors (modBoth p)).image N := Iff.rfl

theorem into_pulled (N : Submodule E (I → E)) {z : J → Full D}
    (hz : (Axes.forget (project D)).map z ∈ N) :
    (vectors (modFull p)).map z ∈ pulled p N := by
  have he : (Axes.forget (project k)).map ((vectors (modFull p)).map z) =
       (vectors (modBoth p)).map ((Axes.forget (project D)).map z) :=
    funext fun i => project_mod p (z (.inr i))
  rw [pulled_iff,he]
  exact (vectors (modBoth p)).mem_image hz

variable [Fintype I] [LinearOrder I] (hb : ∀ i, χ (b (.inl i)) = 1 + X i)

omit [Fintype I] [LinearOrder I] in
include hb in
theorem reduced_axes (i : Bool) : reduced p χ (b (.inl i)) = 1 + X i := by
  rw [reduced_apply,hb,map_add,map_one,residue_X]

include hb in
theorem pulled_bound (N : Submodule E (I → E)) (hn : (differential d).range ≤ N) :
    (differential (form r)).range ≤ pulled p N := by
  let e := Axes.drop (project k) r (project_zero k (reduced p χ) b (reduced_axes p χ b hb))
  rintro _ ⟨w,rfl⟩
  rw [pulled_iff]
  apply (vectors (modBoth p)).image_mono hn
  apply diff_range
  rw [modBoth_tail]
  exact ⟨e.two.map w,e.commute w⟩

omit [LinearOrder I] in
include hb in
theorem pulled_lift (N : Submodule E (I → E))
    (hn : ∀ u, (p:E) • u ∈ N)
    (i : Bool)
    (hl : ∀ w, form r w = 0 → ∃ n : ℕ, lft k (MvPowerSeries Bool k) (X i) ^ n • w ∈ pulled p N)
    {z : I → E} (hz : ∃ t, d z = (p:E) • t) :
    ∃ n : ℕ, first D Bool (X i) ^ n • z ∈ N := by
  obtain ⟨t,ht⟩ := hz
  have he : form (tailRel k (reduced p χ) b) ((vectors (modBoth p)).map z) = 0 := by
    rw [← modBoth_tail,form_vectors,ht,smul_eq_mul,map_mul,modBoth_zero,zero_mul]
  obtain ⟨w,hw,he'⟩ := project_one k (reduced p χ) b (reduced_axes p χ b hb) he
  obtain ⟨n,hn'⟩ := hl _ hw
  refine ⟨n,?_⟩
  rw [← sat_bot N]
  apply (modBoth_chart p).vector_descent
  · intro s hs u
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hs
    exact (mul_smul (p:E) a u).symm ▸ hn (a • u)
  rw [pulled_iff,Extend.smul,map_pow,project_left,he'] at hn'
  rw [Extend.smul,map_pow,modBoth_left,residue_X]
  exact hn'

open DiagonalRegular

def candidates (T : Submodule E (⋀[E]^2 (I → E))) :=
  (low d).generators X₀ Y₀ (p:E) T

include hb in
theorem chart_criterion (T : Submodule E (⋀[E]^2 (I → E)))
    (hi : AlgebraicIndependent k (reduced p χ ∘ b))
    (h : ∀ (P : Ideal R) [P.IsPrime],
      (∃ i : Bool, X i ∉ left k P) →
      ¬ Almost k (Ideal.Quotient.mk (left k P) ∘ reduced p χ ∘ b) →
      (differential (form r)).range ≤ pulled p (candidates p χ b T) →
      (form r).ker ≤ sat P.primeCompl (pulled p (candidates p χ b T))) :
    (low d).Charts X₀ Y₀ (p:E) T := by
  let : IsDomain (MvPowerSeries Bool k) := NoZeroDivisors.to_isDomain _
  let : LinearOrder (Bool ⊕ I) := LinearOrder.lift' _ (Fintype.equivFin _).injective
  let N := candidates p χ b T
  have h₀ : (low d).negligible (p:E) ≤ N := le_sup_of_le_left le_sup_left
  have hn := pulled_bound p χ b hb N (by
    rintro _ ⟨w,rfl⟩
    exact h₀ ((low d).negligible_b _ w))
  have hl (i : Bool) (w) (hw : form r w = 0) :
      ∃ n : ℕ, lft k (MvPowerSeries Bool k) (X i) ^ n • w ∈ pulled p N := by
    apply pow_test
    intro P _ hp
    by_cases ha : Almost k (Ideal.Quotient.mk (left k P) ∘ reduced p χ ∘ b)
    · obtain ⟨s,hs,he⟩ := (clear_at k (reduced p χ) b P hi ha).1 hw
      exact ⟨s,hs,hn he⟩
    exact h P ⟨i,hp⟩ ha hn hw
  have hp (u) : (p:E) • u ∈ N := h₀ ((low d).negligible_p _ _)
  intro z hz
  exact ⟨pulled_lift p χ b hb N hp false (hl false) hz,
    pulled_lift p χ b hb N hp true (hl true) hz⟩

end PlaneDiagonal
end
