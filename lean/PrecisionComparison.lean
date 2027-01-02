module

public import PrecisionReduction
public import SupportReduction

/-!
The comparison square for every prime power, all integral lattice
pairs with nonzero determinant, and all degrees. Reduction is surjective
and agrees with the explicit coefficient maps on cycles.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra PrincipalParts Support Module TensorProduct
open scoped TensorProduct
variable {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
  [Algebra D (MvPowerSeries Bool B)] [Algebra D (MvPowerSeries Bool C)]
  {f h : MvPowerSeries Bool B} {I V : Type} [Fintype I] [LinearOrder I]
  [AddCommGroup V] [Module D V] (b : Basis I D V)
  {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B}
  {g : (I → Both Bool C) →ₗ[Both Bool C] Both Bool C}
local notation "E" => Both Bool B
local notation "F" => Both Bool C
local notation "A" => MvPowerSeries Bool B
local notation "S" => MvPowerSeries Bool C
local notation "l" => first B Bool
local notation "l'" => first C Bool
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 800000

variable (q : MvPowerSeries Bool B →ₐ[D] MvPowerSeries Bool C) (r : Both Bool B →+* Both Bool C)
  (comm : ∀ t, q (mu t) = mu (r t)) (left : ∀ a, r (first B Bool a) = first C Bool (q a))
  (compat : ∀ v, r (d v) = g (r ∘ v))


variable [IsNoetherianRing B] [IsNoetherianRing C]
  (H : SupportPair f h) (J : SupportPair (q f) (q h))
  (hd : ∀ v, mu (d v) = 0) (hg : ∀ v, mu (g v) = 0)

open SupportPair in
def CompatibleReduction (n : ℕ) : Prop :=
  Function.Surjective (H.reduction b q J hd hg n) ∧
  (∀ z, J.comparison b hg n (H.reduction b q J hd hg n z) =
    reduceTensor q f h _ (H.comparison b hd n z)) ∧
  ∀ (k : ℕ) (z : (window d n).cycles (l f ^ k) (l h ^ k)),
    H.reduction b q J hd hg n ((window d n).into (l f) (l h) A k (Submodule.Quotient.mk z)) =
      (window g n).into (l' (q f)) (l' (q h)) S k
        (Submodule.Quotient.mk (send_representative r compat (left_power q r left f k)
          (left_power q r left h k) n z))

include comm in
theorem compatible (hq : Function.Surjective q) (n : ℕ) :
    CompatibleReduction b q r left compat H J hd hg n :=
  ⟨H.reduction_onto b q J hd hg hq n,H.natural_reduction b q J hd hg n,
    H.reduction_value b q r comm left compat J hd hg n⟩

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra IntegralLines
open scoped TensorProduct
attribute [local instance] precisionAlgebra

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
  {x y : PadicInt p × PadicInt p} (hne : area x y ≠ 0)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "v" => (Multiplicative.ofAdd ∘ b)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 640000

theorem precision_comparison (a n : ℕ) :
    ∃ (r : Both Bool D →+* Both Bool (ZMod (p^a))) (R : Reduction (PadicInt.toZModPow a) r),
      Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : Both Bool D)^a} ∧
      CompatibleReduction (V:=↥(V e)) («D»:=D) (kernelBasis e b hb) (reduceSeries p a) r
        R.left (R.send_form (letters e) v)
        (character_pair hne) (prime_power_pair hne a)
        (tail_diagonal e b) (changed_diagonal e b (PadicInt.toZModPow a)) n := by
  obtain ⟨r,R,hr,hk⟩ := precision_both p a
  refine ⟨r,R,hr,hk,?_⟩
  have ht := compatible (V:=↥(V e)) («D»:=D) (kernelBasis e b hb) (reduceSeries p a) r
    R.diagonal R.left (R.send_form (letters e) v)
    (character_pair hne) (prime_power_pair hne a)
    (tail_diagonal e b) (changed_diagonal e b (PadicInt.toZModPow a)) (reduceSeries_onto p a) n
  exact ht

end PlaneDiagonal
end
