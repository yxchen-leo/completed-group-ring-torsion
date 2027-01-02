module

public import DoubleFractions
public import ThickDiagonal

/-!
Principal parts on the formal plane over any commutative ring.
The two negative indices start at minus one. The coordinate action shifts
the corresponding index and drops the term reaching exponent zero.
-/

@[expose] public section

noncomputable section
namespace PrincipalParts
open MvPowerSeries PlaneDiagonal
variable {B : Type} [CommRing B]

local notation "S" => MvPowerSeries Bool B
local notation "X₁" => (X false : S)
local notation "X₂" => (X true : S)
local notation "N" => ℕ × ℕ

/-- Index (i,j) corresponds to the powers (-i-1,-j-1). -/
def exponent (n : ℕ) (i : N) : Bool →₀ ℕ :=
  Finsupp.single false (n-(i.1+1)) + Finsupp.single true (n-(i.2+1))

theorem exp_false (n : ℕ) (i : N) : exponent n i false = n-(i.1+1) := by simp [exponent]
theorem exp_true (n : ℕ) (i : N) : exponent n i true = n-(i.2+1) := by simp [exponent]

def rectangle (n : ℕ) : S →ₗ[B] (N →₀ B) where
  toFun φ := Finsupp.onFinset ((Finset.range n).product (Finset.range n))
    (fun i => if i.1 < n ∧ i.2 < n then coeff (exponent n i) φ else 0) (by
      intro i hi
      apply Finset.mem_product.mpr
      rw [Finset.mem_range,Finset.mem_range]
      by_contra h
      exact hi (ite_eq_right h))
  map_add' φ ψ := by
    ext i
    simp only [Finsupp.onFinset_apply,Finsupp.add_apply,map_add]
    split <;> simp
  map_smul' b φ := by
    ext i
    simp only [Finsupp.onFinset_apply,Finsupp.smul_apply,map_smul,RingHom.id_apply]
    split <;> simp

theorem rect (n : ℕ) (φ : S) (i : N) :
    rectangle n φ i = if i.1 < n ∧ i.2 < n then coeff (exponent n i) φ else 0 := rfl

theorem rect_zero (n : ℕ) (φ : S) :
    rectangle n φ = 0 ↔ φ ∈ box n n := by
  rw [box_iff]
  constructor
  · intro he a ha hb
    let i := (n-(a false+1),n-(a true+1))
    have hi : i.1 < n ∧ i.2 < n := by dsimp [i]; omega
    have hx : exponent n i = a := by
      ext b
      cases b <;> simp only [exp_false,exp_true,i] <;> omega
    have hw := congrArg (fun f : N →₀ B => f i) he
    simpa only [rect,ite_eq_left hi,hx,Finsupp.zero_apply] using hw
  intro h
  ext i
  rw [rect,Finsupp.zero_apply]
  split
  · apply h
    · rw [exp_false]; omega
    rw [exp_true]; omega
  rfl

theorem rect_grow (n k : ℕ) (φ : S) :
    rectangle (n+k) ((X₁*X₂)^k * φ) = rectangle n φ := by
  ext i
  rw [rect,rect,mul_pow,X_pow_eq,X_pow_eq,monomial_mul_monomial,one_mul,coeff_monomial_mul]
  let s := Finsupp.single false k + Finsupp.single true k
  have hf : s false = k := by simp [s]
  have ht : s true = k := by simp [s]
  by_cases hi : i.1 < n ∧ i.2 < n
  · have he : exponent (n+k) i = s + exponent n i := by
      ext b
      cases b <;> simp only [Finsupp.add_apply,exp_false,exp_true,hf,ht] <;> omega
    rw [ite_eq_left (show i.1 < n+k ∧ i.2 < n+k by omega),ite_eq_left hi,he,
      ite_eq_left le_self_add,add_tsub_cancel_left,one_mul]
  rw [ite_eq_right hi]
  split
  · rename_i hk
    have hn : ¬ s ≤ exponent (n+k) i := by
      intro hh
      have hu := Finsupp.le_def.mp hh false
      have hv := Finsupp.le_def.mp hh true
      rw [hf,exp_false] at hu
      rw [ht,exp_true] at hv
      omega
    exact ite_eq_right hn
  rfl

theorem rect_single (n : ℕ) (i : N) (hi : i.1 < n ∧ i.2 < n) (b : B) :
    rectangle n (monomial (exponent n i) b) = Finsupp.single i b := by
  ext j
  rw [rect,coeff_monomial,Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    simp [hi]
  rw [ite_eq_right h]
  split
  · rename_i hj
    apply ite_eq_right
    intro he
    apply h
    have hf := DFunLike.congr_fun he false
    have ht := DFunLike.congr_fun he true
    rw [exp_false,exp_false] at hf
    rw [exp_true,exp_true] at ht
    exact Prod.ext (by omega) (by omega)
  rfl

def rectangles (B : Type) [CommRing B] :
    System (X false : MvPowerSeries Bool B) (X true) ((ℕ × ℕ) →₀ B) where
  f n := (rectangle n).toAddMonoidHom
  grow := rect_grow
  vanish n a ha := (rect_zero n a).mpr ((Support.multiple_ideal _).mp ha)

def coefficients : Plane B →ₗ[B] (N →₀ B) :=
  (rectangles B).restrictLift B (fun n b a => map_smul (rectangle n) b a)

theorem coefficients_at (n : ℕ) (φ : S) :
    coefficients (atLevel X₁ X₂ n φ) = rectangle n φ :=
  (rectangles B).value_at n φ

theorem coeff_injective : Function.Injective (coefficients (B:=B)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,a,rfl⟩ := represent X₁ X₂ z
  rw [coefficients_at,rect_zero] at hz
  exact zero_of_num _ _ n ((Support.multiple_ideal _).mpr hz)

theorem coeff_onto : Function.Surjective (coefficients (B:=B)) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add u v hu hv =>
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact ⟨_,map_add _ a b⟩
  | single i b =>
    let n := i.1+i.2+1
    exact ⟨_,(coefficients_at n _).trans (rect_single n i (by unfold n; omega) b)⟩

def expansion : Plane B ≃ₗ[B] (N →₀ B) :=
  LinearEquiv.ofBijective _ ⟨coeff_injective,coeff_onto⟩

theorem expansion_at (n : ℕ) (φ : S) :
    expansion (atLevel X₁ X₂ n φ) = rectangle n φ := coefficients_at n φ

theorem level_zero (n : ℕ) (φ : S) :
    atLevel X₁ X₂ n φ = 0 ↔ φ ∈ box n n := by
  rw [← rect_zero,← coefficients_at,← map_zero (coefficients (B:=B)),
    coeff_injective.eq_iff]

theorem action (z : Plane B) (i : N) (b : Bool) :
    expansion ((X b : S) • z) i =
    expansion z (if b then (i.1,i.2+1) else (i.1+1,i.2)) := by
  obtain ⟨n,φ,rfl⟩ := represent X₁ X₂ z
  rw [← map_smul,smul_eq_mul,expansion_at,expansion_at,rect,rect,X,coeff_monomial_mul]
  by_cases hi : i.1 < n ∧ i.2 < n
  · rw [ite_eq_left hi,one_mul]
    have he : exponent n i - Finsupp.single b 1 =
        exponent n (if b then (i.1,i.2+1) else (i.1+1,i.2)) := by
      ext c
      cases b <;> cases c <;>
        simp [exp_false,exp_true] <;> omega
    rw [he]
    congr 1
    rw [Finsupp.le_def]
    cases b <;> simp [Bool.forall_bool,Finsupp.single_apply,exp_false,exp_true] <;> omega
  rw [ite_eq_right hi]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    symm <;> apply ite_eq_right <;> omega

theorem principal_free : Module.Free B (Plane B) :=
  Module.Free.of_equiv expansion.symm

end PrincipalParts
end
