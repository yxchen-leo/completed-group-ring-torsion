module

public import ReadTop
public import ThickDiagonal
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Tactic.LinearCombination

/-!
Augmented homology in the finite-denominator model. Powers form a
directed system. For a regular pair, a zero fraction already has zero
numerator modulo the denominator ideal at the original level.
-/

@[expose] public section

noncomputable section
namespace Support
open Module
open scoped TensorProduct
variable {E T P L Q : Type} [CommRing E]
  [AddCommGroup T] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [Module E T] [Module E P] [Module E L] [Module E Q]

def nextPair (x y : E) (i j : ℕ) (h : i ≤ j) : Change (x^i) (y^i) (x^j) (y^j) :=
  ⟨x^(j-i),0,0,y^(j-i),by simp [← pow_add,Nat.sub_add_cancel h],
    by simp [← pow_add,Nat.sub_add_cancel h]⟩

theorem nextPair_det (x y : E) (i j : ℕ) (h : i ≤ j) :
    (nextPair x y i j h).det = (x*y)^(j-i) := by
  simp [Change.det,nextPair,mul_pow]

namespace Low
variable (K : Low E T P L Q) (x y : E)
abbrev Level (i : ℕ) := K.H (x^i) (y^i)

def step (i j : ℕ) (h : i ≤ j) : K.Level x y i →ₗ[E] K.Level x y j :=
  K.enlarge (nextPair x y i j h)

theorem step_mk (i j : ℕ) (h : i ≤ j) (z : K.cycles (x^i) (y^i)) :
    K.step x y i j h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (K.transition (nextPair x y i j h) z) := rfl

theorem directed : DirectedSystem (K.Level x y) (fun ⦃i j⦄ h => K.step x y i j h) := by
  constructor
  · intro i z
    obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [step_mk]
    congr 1
    apply Subtype.ext
    simp [transition,nextPair,Change.det]
  intro k j i h g z
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [step_mk,step_mk,step_mk]
  congr 1
  apply Subtype.ext
  simp only [transition,LinearMap.coe_mk,AddHom.coe_mk,nextPair_det]
  simp [nextPair,← mul_smul,← pow_add,show k-j+(j-i) = k-i by omega]

variable (A : Type) [CommRing A] [Algebra A E]
  [Module A T] [Module A P] [Module A L]
  [IsScalarTower A E T] [IsScalarTower A E P] [IsScalarTower A E L]

def advance (i j : ℕ) (h : i ≤ j) : K.Level x y i →ₗ[A] K.Level x y j :=
  (K.step x y i j h).restrictScalars A

abbrev Supported := DirectLimit (K.Level x y) (K.advance x y A)
def into (i : ℕ) : K.Level x y i →ₗ[A] K.Supported x y A :=
  DirectLimit.of A ℕ _ _ i

theorem representative (z : K.Supported x y A) :
    ∃ i, ∃ t : K.cycles (x^i) (y^i), K.into x y A i (Submodule.Quotient.mk t) = z := by
  obtain ⟨i,u,rfl⟩ := DirectLimit.exists_of z
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact ⟨i,v,rfl⟩

end Low
end Support
end

noncomputable section
namespace PrincipalParts
open Support RingTheory.Sequence
variable {R : Type} [CommRing R] {x y : R}

theorem separate (hr : IsWeaklyRegular R [x,y]) (a b : ℕ) {w : R}
    (hw : x^a ∣ y^b*w) : x^a ∣ w := by
  obtain ⟨hi,hm⟩ := regular_iff.mp hr
  have h : ∀ n : ℕ, ∀ u : R, x ∣ y^n*u → x ∣ u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rintro u ⟨v,hv⟩
      rw [pow_succ',mul_assoc] at hv
      obtain ⟨t,ht,_⟩ := hm (y^n*u) v hv.symm
      exact ih u ⟨t,ht⟩
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    obtain ⟨u,hu⟩ := hw
    rw [pow_succ',mul_assoc] at hu
    obtain ⟨v,rfl⟩ := h b w ⟨_,hu⟩
    rw [mul_left_comm] at hu
    obtain ⟨t,ht⟩ := ih (w := v) ⟨u,hi hu⟩
    exact ⟨t,by rw [ht,pow_succ',mul_assoc]⟩

theorem exact_denominator (hr : IsWeaklyRegular R [x,y]) (n : ℕ) (w : R) :
    atLevel x y n w = 0 ↔ w ∈ Support.multiples R (x^n) (y^n) := by
  refine ⟨fun hw => ?_,zero_of_num _ _ _⟩
  obtain ⟨k,u,v,he⟩ := (zero_iff _ _ _ _).mp hw
  simp only [smul_eq_mul,mul_pow,pow_add] at he
  obtain ⟨s,rfl⟩ := separate hr k (n+k) (w := v)
    ⟨y^k*w - x^n*u,by rw [pow_add]; linear_combination -he⟩
  obtain ⟨hi,_⟩ := regular_iff.mp hr
  have hz : y^k*(w-y^n*s) = x^n*u := by
    apply hi.pow k
    simp only [smul_eq_mul]
    linear_combination he
  obtain ⟨z,hz'⟩ := separate hr n k ⟨u,hz⟩
  exact ⟨z,s,sub_eq_iff_eq_add.mp hz'⟩

end PrincipalParts
end
