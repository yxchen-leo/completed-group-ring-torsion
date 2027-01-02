module

public import SupportEquivalence
public import SupportPairs
public import KoszulExterior
public import PlaneComparison

/-!
Four-term segments at all integral total degrees at least -2,
with zero terms below exterior degree zero. The criterion for direct
limit comparison holds in every such segment for any diagonal entries.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module Support
variable {E P : Type} [CommRing E]
  [AddCommGroup P] [Module E P]
local notation "Λ" n:max => (⋀[E]^n P)

def prior (E P : Type) [CommRing E] [AddCommGroup P] [Module E P] :
    ℕ → Submodule E (ExteriorAlgebra E P)
  | 0 => ⊥
  | n+1 => ⋀[E]^n P
def beforeTwo (E P : Type) [CommRing E] [AddCommGroup P] [Module E P] :
    ℕ → Submodule E (ExteriorAlgebra E P)
  | 0 => ⊥
  | n+1 => prior E P n

variable (d : P →ₗ[E] E)

def lower : (n : ℕ) → (Λ n) →ₗ[E] prior E P n
  | 0 => 0
  | n+1 => boundary d n

def again : (n : ℕ) → prior E P n →ₗ[E] beforeTwo E P n
  | 0 => 0
  | n+1 => lower d n

theorem lower_square (n : ℕ) (w : Λ (n+1)) : lower d n (boundary d n w) = 0 := by
  cases n with
  | zero => rfl
  | succ k => exact square_zero d k w

/-- The part of the homological Koszul complex needed at total degree n-2. -/
def window (n : ℕ) : Low E (beforeTwo E P n) (prior E P n) (Λ n) (Λ (n+1)) where
  d := again d n
  b := lower d n
  c := boundary d n
  db := by
    cases n with
    | zero => exact fun _ => rfl
    | succ k => exact lower_square d k
  bc := lower_square d n

variable [Module.Finite E P] [Free E P]
instance (n : ℕ) : Module.Finite E (prior E P n) := by
  cases n <;> unfold prior <;> infer_instance

instance (n : ℕ) : Free E (prior E P n) := by
  cases n <;> unfold prior <;> infer_instance

instance (n : ℕ) : Module.Finite E (beforeTwo E P n) := by
  cases n <;> unfold beforeTwo <;> infer_instance

instance (n : ℕ) : Free E (beforeTwo E P n) := by
  cases n <;> unfold beforeTwo <;> infer_instance

omit [Module.Finite E P] [Free E P] in
theorem lower_thin {x y : E} (hd : ∀ u, d u ∈ multiples E x y)
    (n : ℕ) (w : Λ n) : lower d n w ∈ multiples (prior E P n) x y := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ k => exact thin d hd k w

end KoszulExterior
end

noncomputable section
namespace PlaneDiagonal.SupportPair
open KoszulExterior Support PlaneAlgebra
variable {B : Type} [CommRing B] [IsNoetherianRing B]
  {f h : MvPowerSeries Bool B} (H : SupportPair f h)
  {P : Type} [AddCommGroup P] [Module (Both Bool B) P] [Module.Finite (Both Bool B) P]
  [Module.Free (Both Bool B) P] {d : P →ₗ[Both Bool B] Both Bool B} (hd : ∀ v, mu (d v) = 0)
local notation "E" => Both Bool B
local notation "l" => first B Bool

include H hd in
theorem all_degrees (n : ℕ) : (window d n).Calculation f h diagonalMap := by
  have ht (k : ℕ) (v : P) : d v ∈ multiples E (l f ^ k) (l h ^ k) := by
    rw [multiple_ideal,H.contraction,hd]
    exact Submodule.zero_mem _
  exact (window d n).calculate _ _ _
    (by simpa using H.regular 1) H.pair_flat H.contraction
    (fun k => lower_thin d (ht k) n) (fun k => thin d (ht k) n)

end PlaneDiagonal.SupportPair
end
