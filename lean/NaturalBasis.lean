module

public import FullTransport
public import FullEnlargement

/-!
For every lift respecting both the form and the diagonal coordinates,
the induced map on supported homology becomes the identity under the
prescribed comparison. In particular its action is independent of the lift.
-/

@[expose] public section
noncomputable section
namespace Support.Low
variable {E T P L Q : Type} [CommRing E]
  [AddCommGroup T] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [Module E T] [Module E P] [Module E L] [Module E Q]
  (K : Low E T P L Q) (x y : E)
  (A : Type) [CommRing A] [Algebra A E]
  [Module A T] [Module A P] [Module A L]
  [IsScalarTower A E T] [IsScalarTower A E P] [IsScalarTower A E L]

theorem from_representatives (C : K.Supported x y A → Prop)
    (h : ∀ (i : ℕ) (z : K.cycles (x^i) (y^i)),
      C (K.into x y A i (Submodule.Quotient.mk z))) (w : K.Supported x y A) : C w := by
  obtain ⟨i,z,rfl⟩ := K.representative x y A w
  exact h i z

end Support.Low
end

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra KoszulExterior SeriesLocal DiagonalRegular RingBalance PrincipalParts
open scoped TensorProduct
variable {G I J B D U : Type} [CommRing B] [AddCommGroup G] [Fintype I] [Fintype J]
  (b : Basis J ℤ G) (c : Basis I ℤ G) (χ : Multiplicative G →* MvPowerSeries Bool B)
local notation "S" => MvPowerSeries Bool B
local notation "fl" => lft B (MvPowerSeries Bool B)
local notation "d" => SeriesLocal.diff B χ
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 360000

variable [CommRing D] [Algebra D (MvPowerSeries Bool B)] [AddCommGroup U] [Module D U]
  [LinearOrder I] [LinearOrder J] (g : U →ₗ[D] (D ⊗[ℤ] G)) {x y : MvPowerSeries Bool B}
  (hg : ∃ r : (D ⊗[ℤ] G) →ₗ[D] U, r.comp g = LinearMap.id)
  (n : ℕ) (H : FullComparison (b.baseChange D) g (form (SeriesLocal.diff B χ ∘ b)) x y n)
  (φ : (I → Full B) ≃ₗ[Full B] (J → Full B))
  (hφ : ∀ v, form (SeriesLocal.diff B χ ∘ c) v = form (SeriesLocal.diff B χ ∘ b) (φ v))
  (hh : ∀ i, (vectors (fullMap B).toRingHom).map (φ (Pi.basisFun (Full B) I i)) =
    coords b (MvPowerSeries Bool B) (c i))
attribute [local irreducible] FullComparison

include hh in
theorem basis_class (i : ℕ) (z : (window (form (d ∘ c)) n).cycles (fl x ^ i) (fl y ^ i)) :
    H.identify hg ((windowIso φ hφ n).onSupport (fl x) (fl y) S
      ((window (form (d ∘ c)) n).into (fl x) (fl y) S i (Submodule.Quotient.mk z))) =
    (transport_full b c χ g n H).identify hg
      ((window (form (d ∘ c)) n).into (fl x) (fl y) S i (Submodule.Quotient.mk z)) := by
  let F := windowIso φ hφ n
  have hm := F.onSupport_mk (fl x) (fl y) S i z
  have ht := H.on_class hg i (F.cycleMap (fl x ^ i) (fl y ^ i) z)
  have hc := (transport_full b c χ g n H).on_class hg i z
  have he := read_lifted (x:=x) (y:=y) (μ:=fullMap B) (k:=i) D b c φ.toLinearMap hh n z.val.2.2.2
  apply onExterior_inj x y n g hg.choose hg.choose_spec
  exact (congrArg (onExterior x y n g) (congrArg (H.identify hg) hm)).trans
    (ht.trans (he.trans hc.symm))

include hh in
theorem natural_basis (w : FullSupportGroup (form (d ∘ c)) x y n) :
    H.identify hg ((windowIso φ hφ n).onSupport (fl x) (fl y) S w) =
      (transport_full b c χ g n H).identify hg w :=
  (window (form (d ∘ c)) n).from_representatives (fl x) (fl y) S
    (fun z => H.identify hg ((windowIso φ hφ n).onSupport (fl x) (fl y) S z) =
      (transport_full b c χ g n H).identify hg z)
    (basis_class b c χ g hg n H φ hφ hh) w

end PlaneDiagonal
end
