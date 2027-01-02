module

public import IntegralExtension
public import LineRealization
public import IntegralImage

/-!
The integral correction argument on a line. A prescribed class on the
smaller open is the restriction of one on the punctured plane plus a
p-power multiple. Both new boundaries remain on that same line.
-/

@[expose] public section

noncomputable section
namespace Support
variable {T A U V L M N P : Type} [CommRing T] [CommRing A]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module T U] [Module T V] [Module A L]
    [Module A M] [Module A N] [Module A P] {σ : T →+* A}

theorem adjust_lift (X : U →ₛₗ[σ] L) (Y : V →ₛₗ[σ] M) (F : U →ₗ[T] V)
    (s₁ : L →ₗ[A] M) (s₂ : N →ₗ[A] P) (g : N →ₗ[A] L) (h : P →ₗ[A] M)
    (extn : ∀ a b, s₁ b = Y a → ∃ w, F w = a ∧ X w = b)
    (he : ∀ u, s₁ (g u) = h (s₂ u)) (q : T)
    (ha : ∀ v, ∃ u r, v = s₂ u + σ q • r)
    (hr : ∀ t ∈ h.range, ∃ c, Y c = t)
    (z : V) (hz : Y z ∈ h.range) :
    ∃ w c, z = F w + q • c ∧ X w ∈ g.range ∧ Y c ∈ h.range := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup T
  obtain ⟨v,hv⟩ := hz
  obtain ⟨u,r,hu⟩ := ha v
  obtain ⟨c,hc⟩ := hr _ ⟨r,rfl⟩
  have ht : s₁ (g u) = Y (z - q • c) := by
    rw [map_sub,map_smulₛₗ,← hv,hu,map_add,map_smul,he,hc,add_sub_cancel_right]
  obtain ⟨w,hw,hg⟩ := extn _ _ ht
  exact ⟨w,c,sub_eq_iff_eq_add.mp hw.symm,⟨u,hg.symm⟩,⟨r,hc.symm⟩⟩

end Support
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

variable {x y : MvPowerSeries Bool B} (X : Coordinates b g d x y)
  (U : Enlargement x y f h) (hg : ∃ r : W →ₗ[D] V, r.comp g = LinearMap.id)
  [IsNoetherianRing B] (H₀ : SupportPair x y)
local notation "F" => Low.rowMap (K) (full_enlargement H₀ U)
local notation "Ω" a:max b:max => Low.OpenOne (K) (fl a) (fl b) 0

include X Y hg in
theorem extend_at (z : Ω f h) (t : H x y ⊗[D] (⋀[D]^2 V))
    (he : U.tensor _ t = Y.delta z) :
    ∃ w, (F).first w = z ∧ X.delta w = t := by
  obtain ⟨v,rfl⟩ := X.bijection.2 t
  have ha : (F).localMap v = (K).connect (fl f) (fl h) z :=
    Y.bijection.1 ((Y.enlarges X U hg H₀ v).trans he)
  obtain ⟨w,hw,hv⟩ := ((K).extension_iff _ z v).mpr ha
  exact ⟨w,hw,congrArg X.output hv⟩


variable {Z : Type} [AddCommGroup Z] [Module D Z] (l : Z →ₗ[D] V)

def Corrects (q : T) : Prop :=
  ∀ z : Ω f h, Y.delta z ∈ (onExterior f h 2 l).range →
    ∃ (w : Ω x y) (c : Ω f h), z = (F).first w + q • c ∧
      X.delta w ∈ (onExterior x y 2 l).range ∧ Y.delta c ∈ (onExterior f h 2 l).range

set_option maxHeartbeats 330000 in
include X Y hg in
theorem correct_open (q : T)
    (ha : ∀ t, ∃ a c, t = U.fractions a + fullMap B q • c)
    (hr : ∀ t ∈ (onExterior f h 2 l).range, ∃ c, Y.delta c = t) :
    Y.Corrects X U H₀ l q := by
  exact Support.adjust_lift X.delta Y.delta (F).first (U.tensor _) (U.tensor _)
    (onExterior x y 2 l) (onExterior f h 2 l)
    (Y.extend_at X U hg H₀) (U.exterior 2 l) q
    (U.mod_tensor (fullMap B q) ha) hr

end Coordinates
end FullComparison
end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Filter PrincipalParts Module IntegralLines RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
attribute [local instance] axesOrder
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i) (l : Met e)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "d" => form (SeriesLocal.diff D (letters e) ∘ b)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000

local instance (l : Lines p) : AddCommGroup (W e l) :=
  Module.addCommMonoidToAddCommGroup D

attribute [local irreducible] FullComparison.Coordinates FullComparison.Coordinates.Corrects

omit [Fintype I] [LinearOrder I] in
theorem axial_full {x y : D × D} (hx : area x y ≠ 0) (a : ℕ) :
    ∀ z, ∃ u c, z = (axial_enlargement x y).fractions u + fullMap D ((p:T)^a) • c := by
  rw [map_pow,map_natCast]
  exact (axial_mod hx a).1

include hb in
theorem line_extension :
    ∃ (α : U e l.val) (j : Bool), area (e α.val) (coordAxis p j) ≠ 0 ∧
      (∀ y : U e l.val, ∃ c : D, e y.val = c • e α.val) ∧
      ∃ (X₀ : FullComparison.Coordinates (V:=↥(V e)) (W:=D ⊗[ℤ] G)
          (b.baseChange D) (V e).subtype (d) (X false) (X true))
        (Y : FullComparison.Coordinates (V:=↥(V e)) (W:=D ⊗[ℤ] G)
          (b.baseChange D) (V e).subtype (d)
          (direction (e α.val)) (direction (coordAxis p j))),
        ∀ a : ℕ, Y.Corrects (Z:=↥(W e l.val)) (V:=↥(V e)) (W:=D ⊗[ℤ] G) («D»:=D)
          (x:=X false) (y:=X true) X₀
          (axial_enlargement (e α.val) (coordAxis p j)) pair_origin
          (W e l.val).subtype ((p:T)^a) := by
  have H := one_line_image e b hb l
  let α := H.choose
  let j := H.choose_spec.choose
  have ht := H.choose_spec.choose_spec
  let Y := ht.2.2.choose
  have hr := ht.2.2.choose_spec
  have X₀ : FullComparison.Coordinates (V:=↥(V e)) (W:=D ⊗[ℤ] G)
          (b.baseChange D) (V e).subtype (d) (X false) (X true) :=
    originCoordinates e b hb
  refine ⟨α,j,ht.1,ht.2.1,X₀,Y,fun a => ?_⟩
  refine Y.correct_open (Z:=↥(W e l.val)) (V:=↥(V e)) (W:=D ⊗[ℤ] G) («D»:=D)
          (x:=X false) (y:=X true) X₀
    (axial_enlargement (e α.val) (coordAxis p j)) (lattice_split e b hb) pair_origin
    (W e l.val).subtype ((p:T)^a)
    (axial_full ht.1 a) ?_
  intro t h
  have he := ((hr t).mp h).exists
  have u := he.choose_spec
  exact ⟨_,u.choose_spec.2.2⟩

end PlaneDiagonal
end
