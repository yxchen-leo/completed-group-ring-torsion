module

public import FullEnlargement
public import SupportReduction

/-!
Reduction of supported homology on the full complex. The resulting
semilinear map is onto for surjective coefficient maps and sends
every augmented representative to its componentwise image.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra SeriesLocal PrincipalParts Module RingBalance DiagonalRegular
open scoped TensorProduct
variable {B D V W J : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]
  [Fintype J] [LinearOrder J]
  {b : Basis J D W} {g : V →ₗ[D] W}
  {f h : MvPowerSeries Bool B} {d : (J → Full B) →ₗ[Full B] Full B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000


namespace FullComparison
variable {C : Type} [CommRing C] [Algebra D (MvPowerSeries Bool C)]
  (q : MvPowerSeries Bool B →ₐ[D] MvPowerSeries Bool C) (r : Full B →+* Full C)
  (comm : ∀ t, q (fullMap B t) = fullMap C (r t))
  (left : ∀ a, r (lft B (MvPowerSeries Bool B) a) = lft C (MvPowerSeries Bool C) (q a))
  {d' : (J → Full C) →ₗ[Full C] Full C}
  (compat : ∀ v, r (d v) = d' (r ∘ v))
local notation "A" => MvPowerSeries Bool C
local notation "R" => Full C
local notation "l'" => lft C (MvPowerSeries Bool C)
variable {n : ℕ} (F : FullComparison b g d f h n) (F' : FullComparison b g d' (q f) (q h) n)
  (hg : ∃ u : W →ₗ[D] V, u.comp g = LinearMap.id)

include comm in
theorem read_reduced (b : Basis J D W) (k : ℕ) (w : ⋀[T]^n (J → T)) :
    reduceTensor q f h _ (readTop f h (fullMap B) (b.exteriorPower n)
      ((Pi.basisFun T J).exteriorPower n) k w) =
    readTop (q f) (q h) (fullMap C) (b.exteriorPower n)
      ((Pi.basisFun R J).exteriorPower n) k (send r n w) := by
  rw [readTop_apply,readTop_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [reduceTensor_tmul,send_repr]
  exact congrArg (fun u => atLevel (q f) (q h) k u ⊗ₜ[D] b.exteriorPower n j) (comm _)

include left in
theorem power (x : S) (k : ℕ) : r (fl x ^ k) = l' (q x) ^ k := by
  rw [map_pow,left]

include F F' hg

def reduction : FullSupportGroup d f h n →ₛₗ[q.toRingHom] FullSupportGroup d' (q f) (q h) n :=
  (F'.identify hg).symm.toLinearMap.comp
    ((changeCoefficients q f h (↥(⋀[D]^n V))).comp (F.identify hg).toLinearMap)

theorem natural_reduction (z : FullSupportGroup d f h n) :
    F'.identify hg (F.reduction q F' hg z) = reduceTensor q f h _ (F.identify hg z) :=
  (F'.identify hg).apply_symm_apply _

theorem reduction_onto (hq : Function.Surjective q) :
    Function.Surjective (F.reduction q F' hg) := by
  have h₁ := reduceTensor_onto (V:=↥(⋀[D]^n V)) q f h hq
  have h₂ := (F'.identify hg).symm.surjective.comp
    (h₁.comp (F.identify hg).surjective)
  exact h₂

include comm left compat in
theorem reduction_value (k : ℕ) (z : (window d n).cycles (fl f ^ k) (fl h ^ k)) :
    F.reduction q F' hg ((window d n).into (fl f) (fl h) S k (Submodule.Quotient.mk z)) =
      (window d' n).into (l' (q f)) (l' (q h)) A k
        (Submodule.Quotient.mk (send_representative r compat (power q r left f k)
          (power q r left h k) n z)) := by
  apply (F'.identify hg).injective
  apply onExterior_inj (q f) (q h) n g hg.choose hg.choose_spec
  let w := (window d n).into (fl f) (fl h) S k (Submodule.Quotient.mk z)
  have hn := congrArg (onExterior (q f) (q h) n g) (F.natural_reduction q F' hg w)
  have hx := congrArg (reduceTensor q f h (↥(⋀[D]^n W))) (F.on_class hg k z)
  have hy := F'.on_class hg k (send_representative r compat (power q r left f k)
    (power q r left h k) n z)
  have hu := read_reduced (f:=f) (h:=h) q r comm b k z.val.2.2.2
  exact hn.trans ((reduceTensor_inclusion q f h n g (F.identify hg w)).symm.trans
    (hx.trans (hu.trans hy.symm)))

def Preserves : Prop :=
  Function.Surjective (F.reduction q F' hg) ∧
  (∀ z, F'.identify hg (F.reduction q F' hg z) = reduceTensor q f h _ (F.identify hg z)) ∧
  ∀ (k : ℕ) (z : (window d n).cycles (fl f ^ k) (fl h ^ k)),
    F.reduction q F' hg ((window d n).into (fl f) (fl h) S k (Submodule.Quotient.mk z)) =
      (window d' n).into (l' (q f)) (l' (q h)) A k
        (Submodule.Quotient.mk (send_representative r compat (power q r left f k)
          (power q r left h k) n z))

include comm left compat in
theorem preserves (hq : Function.Surjective q) : F.Preserves q r left compat F' hg :=
  ⟨F.reduction_onto q F' hg hq,F.natural_reduction q F' hg,
    F.reduction_value q r comm left compat F' hg⟩

end FullComparison
end PlaneDiagonal
end
