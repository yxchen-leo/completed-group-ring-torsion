module

public import DescentOfCharts
public import FullEnlargement
public import LowCoordinates

/-!
Read the supported group in the exact sequence through the full
diagonal comparison. On every representative only the overlap in
exterior degree two contributes.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommMonoid N] [Module S N] (μ : R →+* S) (j : M →ₗ[S] N)
  (s : ℕ → L →ₛₗ[μ] N)

theorem read_classes (hj : Function.Injective j)
    (hr : ∀ i (z : K.cycles (x^i) (y^i)), s i z.val.2.2.2 ∈ j.range)
    (hs : ∀ i (z : K.cycles (x^i) (y^i)), z ∈ K.bounds (x^i) (y^i) → s i z.val.2.2.2 = 0)
    (hg : ∀ i k w, s (i+k) ((x*y)^k • w) = s i w) :
    ∃ g : K.LocalHomology x y →ₛₗ[μ] M, ∀ i (z : K.cycles (x^i) (y^i)),
      j (g (K.localAt x y i (Submodule.Quotient.mk z))) = s i z.val.2.2.2 := by
  let a := (LinearEquiv.ofInjective j hj).symm
  let b (i : ℕ) := a.toLinearMap.comp (((s i).comp (K.top (x^i) (y^i))).codRestrict j.range (hr i))
  have hb (i : ℕ) (z : K.cycles (x^i) (y^i)) : j (b i z) = s i z.val.2.2.2 :=
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply ⟨_,hr i z⟩)
  let c (i : ℕ) := (K.bounds (x^i) (y^i)).liftQ (b i)
    (fun z hz => LinearMap.mem_ker.mpr (hj ((hb i z).trans ((hs i z hz).trans (map_zero j).symm))))
  let := Module.compHom M μ
  let u (i : ℕ) : K.Level x y i →ₗ[R] M :=
    { toFun := c i
      map_add' := map_add (c i)
      map_smul' := map_smulₛₗ (c i) }
  have hu (i k : ℕ) (h : i ≤ k) (z : K.Level x y i) :
      u k (K.advance x y R i k h z) = u i z := by
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    apply hj
    change j (b k (K.transition (nextPair x y i k h) w)) = j (b i w)
    rw [hb,hb]
    change s k ((nextPair x y i k h).det • w.val.2.2.2) = _
    rw [nextPair_det]
    have h' := hg i (k-i) w.val.2.2.2
    rwa [Nat.add_sub_of_le h] at h'
  let t := Module.DirectLimit.lift R ℕ _ _ u hu
  refine ⟨{ toFun := t, map_add' := map_add t, map_smul' := map_smul t },?_⟩
  intro i z
  change j (t _) = _
  unfold t localAt into
  erw [Module.DirectLimit.lift_of]
  exact hb i z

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


variable (F : FullComparison b g d f h 2) (hg : ∃ r : W →ₗ[D] V, r.comp g = LinearMap.id)
local notation "K" => PlaneKoszul.low d
local notation "E" => (⋀[T]^2 (J → T))
local notation "N" => H f h ⊗[D] (⋀[D]^2 V)
local notation "Z" => H f h ⊗[D] (⋀[D]^2 W)
local notation "s" => readTop f h (fullMap B) (b.exteriorPower 2) (Basis.exteriorPower 2 (Pi.basisFun T J))
local notation "j₀" => onExterior f h 2 g

def Coordinates (b : Basis J D W) (g : V →ₗ[D] W)
    (d : (J → T) →ₗ[T] T) (f h : S) : Prop :=
  ∃ t : (PlaneKoszul.low d).LocalHomology (fl f) (fl h) →ₛₗ[(fullMap B).toRingHom]
    H f h ⊗[D] (⋀[D]^2 V), Function.Bijective t ∧
    ∀ i (z : (PlaneKoszul.low d).cycles (fl f ^ i) (fl h ^ i)),
      onExterior f h 2 g (t ((PlaneKoszul.low d).localAt (fl f) (fl h) i
        (Submodule.Quotient.mk z))) =
        readTop f h (fullMap B) (b.exteriorPower 2)
          ((Pi.basisFun T J).exteriorPower 2) i z.val.2.2.2

include F hg in
theorem classes [IsNoetherianRing B] (H : SupportPair f h) :
    ∃ t : (K).LocalHomology (fl f) (fl h) →ₛₗ[(fullMap B).toRingHom] N,
      ∀ i (z : (K).cycles (fl f ^ i) (fl h ^ i)),
        j₀ (t ((K).localAt (fl f) (fl h) i (Submodule.Quotient.mk z))) = s i z.val.2.2.2 := by
  let a (i : ℕ) : E →ₛₗ[(fullMap B).toRingHom] Z :=
    { toFun := s i
      map_add' := map_add (s i)
      map_smul' := fun r w => readTop_scale _ _ _ _ _ _ _ _ }
  refine (K).read_classes _ _ _ _ a (onExterior_inj f h 2 g hg.choose hg.choose_spec) ?_ ?_ ?_
  · intro i z
    exact ⟨_,F.on_class hg i (encode d _ _ z)⟩
  · intro i z hz
    have ht := (encode_bounds d (full_parameter B H i) z).mpr hz
    have hh := F.on_class hg i (encode d _ _ z)
    let c := (window d 2).into (fl f) (fl h) S i
    have h₁ := (congrArg c ((Submodule.Quotient.mk_eq_zero _).mpr ht)).trans (map_zero c)
    have h₂ := (congrArg (F.identify hg) h₁).trans (map_zero _)
    have h₃ := (congrArg (j₀) h₂).trans (map_zero _)
    exact hh.symm.trans h₃
  intro i k w
  rw [← map_mul,← map_pow]
  change s (i+k) (algebraMap S T _ • w) = s i w
  rw [IsScalarTower.algebraMap_smul]
  exact readTop_grows _ _ _ _ _ _ _ _

end FullComparison
end PlaneDiagonal
end

noncomputable section
namespace KoszulExterior
open PlaneKoszul Support Module

variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (d : P →ₗ[R] R)
  {x y f h : R}

theorem encode_transition (e : Change x y f h) (z : (low d).cycles x y) :
    (window d 2).transition e (encode d x y z) =
      encode d f h ((low d).transition e z) := by
  apply Subtype.ext
  simp only [Low.transition,encode,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
  rfl

end KoszulExterior
end
