module

public import RowComparison
public import EqualSupports

/-!
The connecting image is the diagonal fraction on the overlap, read
in the split lattice. Restriction to the smaller open corresponds
to enlargement of the supporting closed set, with no inversion of p.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable {x y f h : R} (U : Enlargement x y f h)

theorem natural_values {D M N : Type} [CommRing D] (p : D →+* R)
    {r s t u : D} (V : Enlargement r s t u) (W : Enlargement (p r) (p s) (p t) (p u))
    (a : K.LocalHomology (p r) (p s) → M) (b : K.LocalHomology (p t) (p u) → N) (c : M → N)
    (H : ∀ i j (e : Change (r^i) (s^i) (t^j) (u^j)) (z : K.cycles (p r ^ i) (p s ^ i)),
      b (K.localAt (p t) (p u) j (Submodule.Quotient.mk (K.transition (e.send p) z))) =
        c (a (K.localAt (p r) (p s) i (Submodule.Quotient.mk z))))
    (z : K.LocalHomology (p r) (p s)) :
    b ((K.rowMap W).localMap z) = c (a z) := by
  obtain ⟨i,w,hw⟩ := K.representative (p r) (p s) R z
  change K.localAt (p r) (p s) i (Submodule.Quotient.mk w) = z at hw
  rw [← hw,(K.rowMap W).support i _ ((V.matrix i).send p)]
  exact H i _ _ _

theorem delta_values {M N : Type} (a : K.LocalHomology x y → M)
    (b : K.LocalHomology f h → N) (c : M → N)
    (H : ∀ z, b ((K.rowMap U).localMap z) = c (a z)) (z : K.OpenOne x y 0) :
    b (K.connect f h ((K.rowMap U).first z)) = c (a (K.connect x y z)) :=
  (congrArg b (DFunLike.congr_fun (K.row_natural U).2.1 z)).trans (H _)

end Support.Low
end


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


open Support
namespace FullComparison


namespace Coordinates
variable (Y : Coordinates b g d f h)
local notation "K" => PlaneKoszul.low d
local notation "E" => (⋀[T]^2 (J → T))
local notation "N" => H f h ⊗[D] (⋀[D]^2 V)
local notation "Z" => H f h ⊗[D] (⋀[D]^2 W)
local notation "s" => readTop f h (fullMap B) (b.exteriorPower 2) (Basis.exteriorPower 2 (Pi.basisFun T J))
local notation "j₀" => onExterior f h 2 g

include Y
def output : (K).LocalHomology (fl f) (fl h) →ₛₗ[(fullMap B).toRingHom] N := Y.choose

theorem bijection : Function.Bijective Y.output := Y.choose_spec.1

theorem apply_at (i : ℕ) (z : (K).cycles (fl f ^ i) (fl h ^ i)) :
    j₀ (Y.output ((K).localAt (fl f) (fl h) i (Submodule.Quotient.mk z))) = s i z.val.2.2.2 :=
  Y.choose_spec.2 i z

def delta : (K).OpenOne (fl f) (fl h) 0 →ₛₗ[(fullMap B).toRingHom] N :=
  Y.output.comp ((K).connect (fl f) (fl h))

theorem delta_at (i : ℕ) (z : (K).near (fl f) (fl h) 0 i) :
    j₀ (Y.delta ((K).oneAt (fl f) (fl h) 0 i (Submodule.Quotient.mk z))) =
      s i z.val.2.2 := by
  have h₁ := (K).connect_value (fl f) (fl h) i (Submodule.Quotient.mk z)
  have h₂ := congrArg (fun v => j₀ (Y.output v)) h₁
  exact h₂.trans (Y.apply_at i ((K).zeroFace (fl f) (fl h) i z))

variable {x y : MvPowerSeries Bool B} (X : Coordinates b g d x y)
  (U : Enlargement x y f h)
  (hg : ∃ r : W →ₗ[D] V, r.comp g = LinearMap.id)

include X hg in
theorem enlarges [IsNoetherianRing B] (H : SupportPair x y)
    (z : (K).LocalHomology (fl x) (fl y)) :
    Y.output (((K).rowMap (full_enlargement H U)).localMap z) =
      U.tensor _ (X.output z) := by
  refine (K).natural_values (fl) U (full_enlargement H U) X.output Y.output (U.tensor _) ?_ z
  intro i j e w
  have hu := U.read (fullMap B) (b.exteriorPower 2) ((Pi.basisFun T J).exteriorPower 2)
    e w.val.2.2.2
  have hz := Y.apply_at j ((K).transition (e.send (fl)) w)
  have ha := congrArg (U.tensor (D:=D) (↥(⋀[D]^2 W))) (X.apply_at i w)
  have h₁ := U.exterior 2 g (X.output ((K).localAt (fl x) (fl y) i (Submodule.Quotient.mk w)))
  exact onExterior_inj f h 2 g hg.choose hg.choose_spec
    (hz.trans (hu.symm.trans (ha.symm.trans h₁)))

include X hg in
theorem delta_enlarges [IsNoetherianRing B] (H : SupportPair x y)
    (z : (K).OpenOne (fl x) (fl y) 0) :
    Y.delta (((K).rowMap (full_enlargement H U)).first z) =
      U.tensor _ (X.delta z) := by
  exact (K).delta_values (full_enlargement H U) X.output Y.output (U.tensor _)
    (Y.enlarges X U hg H) z

end Coordinates
end FullComparison
end PlaneDiagonal
end
