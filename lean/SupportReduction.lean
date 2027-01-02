module

public import FractionReduction
public import ExteriorReduction

/-!
Naturality under reduction of coefficients. The semilinear comparison
square commutes. At every denominator the induced homology map sends
a representative to its componentwise reduction, carrying boundaries
to boundaries in every degree.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Support
variable {R S I : Type} [CommRing R] [CommRing S] (q : R →+* S)
  {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S}
  (hd : ∀ v : I → R, q (d v) = d' (q ∘ v))
  {x y : R} {x' y' : S} (hx : q x = x') (hy : q y = y')

include hd hx hy
theorem send_cycle (n : ℕ) {t u v w} (hz : (window d n).Cycle x y t u v w) :
    (window d' n).Cycle x' y' (twice q n t) (previous q n u)
      (previous q n v) (send q n w) := by
  change again d n u = _ ∧ again d n v = _ ∧ lower d n w = _ at hz
  refine ⟨?_,?_,?_⟩
  · change again d' n _ = _
    rw [← send_again q hd,hz.1,map_smulₛₗ,hx]
  · change again d' n _ = _
    rw [← send_again q hd,hz.2.1,map_smulₛₗ,hy]
  change lower d' n _ = _
  rw [← send_lower q hd,hz.2.2,map_sub,map_smulₛₗ,map_smulₛₗ,hx,hy]

def send_representative (n : ℕ) (z : (window d n).cycles x y) : (window d' n).cycles x' y' :=
  ⟨(_,_,_,_),send_cycle q hd hx hy n z.property⟩

theorem send_bound (n : ℕ) {z : (window d n).cycles x y} (hz : z ∈ (window d n).bounds x y) :
    send_representative q hd hx hy n z ∈ (window d' n).bounds x' y' := by
  obtain ⟨a,b,c,u,ha,hb,hc,hu⟩ := hz
  refine ⟨previous q n a,send q n b,send q n c,send q (n+1) u,?_,?_,?_,?_⟩
  · change twice q n z.val.1 = again d' n _
    rw [ha]
    exact send_again q hd n a
  · change previous q n z.val.2.1 = _ + lower d' n _
    rw [hb,map_add,map_smulₛₗ,hx,← send_lower q hd]
    rfl
  · change previous q n z.val.2.2.1 = _ + lower d' n _
    rw [hc,map_add,map_smulₛₗ,hy,← send_lower q hd]
    rfl
  change send q n z.val.2.2.2 = _ + boundary d' n _
  rw [hu,map_add,map_sub,map_smulₛₗ,map_smulₛₗ,hx,hy,← send_boundary q hd]
  rfl

end KoszulExterior
end

noncomputable section
namespace PrincipalParts
open TensorProduct
open scoped TensorProduct
variable {A C D : Type} [CommRing A] [CommRing C] [CommRing D] [Algebra D A] [Algebra D C]
  (q : A →ₐ[D] C) (x y : A) {V : Type} [AddCommGroup V] [Module D V]

theorem reduceTensor_scale (a : A) (z : H x y ⊗[D] V) :
    reduceTensor q x y V (a • z) = q a • reduceTensor q x y V z := by
  induction z using TensorProduct.inductionOn with
  | tmul t v =>
    simp only [smul_tmul',reduceTensor,map_tmul,changeBase_scale]
  | add a b ha hb => rw [smul_add,map_add,map_add,smul_add,ha,hb]

def changeCoefficients (V : Type) [AddCommGroup V] [Module D V] :
    H x y ⊗[D] V →ₛₗ[q.toRingHom] H (q x) (q y) ⊗[D] V :=
  ⟨(reduceTensor q x y V).toAddHom,reduceTensor_scale q x y⟩

end PrincipalParts
end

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

include comm in
theorem read_reduced (n k : ℕ) (w : ⋀[E]^n (I → E)) :
    reduceTensor q f h _ (readTop f h diagonalMap (b.exteriorPower n)
      ((Pi.basisFun E I).exteriorPower n) k w) =
    readTop (q f) (q h) diagonalMap (b.exteriorPower n)
      ((Pi.basisFun F I).exteriorPower n) k (send r n w) := by
  rw [readTop_apply,readTop_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [reduceTensor_tmul,send_repr]
  exact congrArg (fun u => atLevel (q f) (q h) k u ⊗ₜ[D] b.exteriorPower n j) (comm _)

namespace SupportPair
variable [IsNoetherianRing B] [IsNoetherianRing C]
  (H : SupportPair f h) (J : SupportPair (q f) (q h))
  (hd : ∀ v, mu (d v) = 0) (hg : ∀ v, mu (g v) = 0)

def reduction (n : ℕ) :
    Cohomology d f h n →ₛₗ[q.toRingHom] Cohomology g (q f) (q h) n :=
  (J.comparison b hg n).symm.toLinearMap.comp
    ((changeCoefficients q f h (↥(⋀[D]^n V))).comp (H.comparison b hd n).toLinearMap)

theorem natural_reduction (n : ℕ) (z : Cohomology d f h n) :
    J.comparison b hg n (H.reduction b q J hd hg n z) =
      reduceTensor q f h _ (H.comparison b hd n z) :=
  (J.comparison b hg n).apply_symm_apply _

theorem reduction_onto (hq : Function.Surjective q) (n : ℕ) :
    Function.Surjective (H.reduction b q J hd hg n) := by
  have h₁ := reduceTensor_onto (V:=↥(⋀[D]^n V)) q f h hq
  have h₂ := (J.comparison b hg n).symm.surjective.comp
    (h₁.comp (H.comparison b hd n).surjective)
  exact h₂

include left in
omit [Fintype I] [LinearOrder I] [IsNoetherianRing B] [IsNoetherianRing C] in
theorem left_power (x : A) (k : ℕ) : r (l x ^ k) = l' (q x) ^ k := by
  rw [map_pow,left]

include comm left compat in
theorem reduction_value (n k : ℕ)
    (z : (window d n).cycles (l f ^ k) (l h ^ k)) :
    H.reduction b q J hd hg n ((window d n).into (l f) (l h) A k (Submodule.Quotient.mk z)) =
      (window g n).into (l' (q f)) (l' (q h)) S k
        (Submodule.Quotient.mk (send_representative r compat (left_power q r left f k)
          (left_power q r left h k) n z)) := by
  apply (J.comparison b hg n).injective
  have he := H.natural_reduction b q J hd hg n
    ((window d n).into (l f) (l h) A k (Submodule.Quotient.mk z))
  have hx := H.comparison_value b hd n k z
  have hy := J.comparison_value b hg n k (send_representative r compat (left_power q r left f k)
    (left_power q r left h k) n z)
  have ht := read_reduced (f:=f) (h:=h) b q r comm n k z.val.2.2.2
  exact he.trans ((congrArg (reduceTensor q f h _) hx).trans (ht.trans hy.symm))

end SupportPair
end PlaneDiagonal
end
