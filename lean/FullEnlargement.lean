module

public import FullComparison
public import EnlargeSupport

/-!
Identifying the supported group with the source of the split
exterior inclusion. Enlargement agrees on representatives with every
valid change of denominators, including non-diagonal changes.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open KoszulExterior PlaneAlgebra SeriesLocal PrincipalParts Module RingBalance DiagonalRegular
open scoped TensorProduct
variable {B D I V W J : Type} [CommRing B] [CommRing D] [Algebra D (MvPowerSeries Bool B)]
  [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]
  [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  {b : Basis J D W} {g : V →ₗ[D] W}
  {f h : MvPowerSeries Bool B} {d : (J → Full B) →ₗ[Full B] Full B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000


open Support
namespace FullComparison

theorem same_image {A P Q U : Type} [CommRing A] [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid U] [Module A P] [Module A Q] [Module A U]
    (j : P →ₗ[A] U) (t : Q →ₗ[A] U) (hj : Function.Injective j)
    (ht : Function.Injective t) (hr : j.range = t.range) :
    ∃ w : P ≃ₗ[A] Q, ∀ a, t (w a) = j a := by
  let u := (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hr)
  let v := LinearEquiv.ofInjective t ht
  exact ⟨u.trans v.symm,fun a => congrArg Subtype.val (v.apply_symm_apply (u a))⟩

variable {n : ℕ} (F : FullComparison b g d f h n) (hg : ∃ r : W →ₗ[D] V, r.comp g = LinearMap.id)
include F hg
theorem representation :
    ∃ u : FullSupportGroup d f h n ≃ₗ[S] H f h ⊗[D] (⋀[D]^n V),
      ∀ (k : ℕ) (z : (window d n).cycles (fl f ^ k) (fl h ^ k)),
        onExterior f h n g (u ((window d n).into (fl f) (fl h) S k (Submodule.Quotient.mk z))) =
          readTop f h (fullMap B) (b.exteriorPower n)
            ((Pi.basisFun T J).exteriorPower n) k z.val.2.2.2 := by
  unfold FullComparison at F
  let j := F.choose
  have hh := F.choose_spec
  have he := same_image j (onExterior f h n g) hh.1 (onExterior_inj f h n g hg.choose hg.choose_spec) hh.2.1
  exact ⟨he.choose,fun k z => (he.choose_spec _).trans (hh.2.2 k z)⟩

def identify : FullSupportGroup d f h n ≃ₗ[S] H f h ⊗[D] (⋀[D]^n V) :=
  (F.representation hg).choose

theorem on_class (k : ℕ) (z : (window d n).cycles (fl f ^ k) (fl h ^ k)) :
    onExterior f h n g (F.identify hg ((window d n).into (fl f) (fl h) S k
      (Submodule.Quotient.mk z))) = readTop f h (fullMap B) (b.exteriorPower n)
        ((Pi.basisFun T J).exteriorPower n) k z.val.2.2.2 :=
  (F.representation hg).choose_spec k z

variable {x y : MvPowerSeries Bool B} (X : FullComparison b g d x y n) (U : Enlargement x y f h)
include X

def enlarge : FullSupportGroup d x y n →ₗ[S] FullSupportGroup d f h n :=
  (F.identify hg).symm.toLinearMap.comp
    ((U.tensor (D:=D) (↥(⋀[D]^n V))).comp (X.identify hg).toLinearMap)

theorem natural (z : FullSupportGroup d x y n) :
    F.identify hg (F.enlarge hg X U z) =
      U.tensor _ (X.identify hg z) :=
  (F.identify hg).apply_symm_apply _

theorem enlarge_value (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j))
    (z : (window d n).cycles (fl x ^ i) (fl y ^ i)) :
    F.enlarge hg X U ((window d n).into (fl x) (fl y) S i (Submodule.Quotient.mk z)) =
      (window d n).into (fl f) (fl h) S j
        (Submodule.Quotient.mk ((window d n).transition (e.send (fl)) z)) := by
  apply (F.identify hg).injective
  apply onExterior_inj f h n g hg.choose hg.choose_spec
  let w := (window d n).into (fl x) (fl y) S i (Submodule.Quotient.mk z)
  have hn := congrArg (onExterior f h n g) (F.natural hg X U w)
  have hx := congrArg (U.tensor (D:=D) (↥(⋀[D]^n W))) (X.on_class hg i z)
  have hy := F.on_class hg j ((window d n).transition (e.send (fl)) z)
  have hu := U.read (fullMap B) (b.exteriorPower n) ((Pi.basisFun T J).exteriorPower n)
    e z.val.2.2.2
  exact hn.trans ((U.exterior n g (X.identify hg w)).symm.trans (hx.trans (hu.trans hy.symm)))

end FullComparison
end PlaneDiagonal
end
