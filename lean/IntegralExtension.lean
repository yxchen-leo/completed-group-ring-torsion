module

public import EqualSupports
public import FractionReduction
public import FullPrecision

/-!
An integral punctured class extends precisely when its boundary
descends to the original support. The change on principal parts is
bijective modulo each p-power even when the integral supports differ.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) {x y f h : R} (U : Enlargement x y f h)

/-- A punctured class extends precisely when its boundary comes from
the smaller closed support. This assertion is integral. -/
theorem extension_iff (z : K.OpenOne f h 0) (t : K.LocalHomology x y) :
    (∃ w, (K.rowMap U).first w = z ∧ K.connect x y w = t) ↔
    (K.rowMap U).localMap t = K.connect f h z := by
  have hr := K.row_natural U
  have h₁ (w) : K.connect f h ((K.rowMap U).first w) =
      (K.rowMap U).localMap (K.connect x y w) := DFunLike.congr_fun hr.2.1 w
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact (h₁ w).symm
  intro ht
  let : AddCommGroup (K.OpenOne f h 0) := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup (K.LocalHomology f h) := Module.addCommMonoidToAddCommGroup R
  have hz : K.bottom x y t = 0 := by
    have he : K.bottom f h ((K.rowMap U).localMap t) = K.bottom x y t :=
      DFunLike.congr_fun hr.2.2.1 t
    rw [← he,ht]
    exact ((K.bottom_kernel f h) _).mpr ⟨z,rfl⟩
  obtain ⟨u,hu⟩ := ((K.bottom_kernel x y) _).mp hz
  obtain ⟨v,hv⟩ := ((K.connect_kernel f h) (z - (K.rowMap U).first u)).mp
    (by rw [map_sub,h₁,hu,ht,sub_self])
  refine ⟨u + K.restrictOne x y v,?_,?_⟩
  · have hs : (K.rowMap U).first (K.restrictOne x y v) = K.restrictOne f h v :=
      DFunLike.congr_fun hr.1 v
    rw [map_add,hs,hv,add_sub_cancel]
  have h₀ : K.connect x y (K.restrictOne x y v) = 0 :=
    ((K.connect_kernel x y) _).mpr ⟨v,rfl⟩
  rw [map_add,hu,h₀,add_zero]

end Support.Low
end

noncomputable section
namespace Support.Enlargement
open PrincipalParts Module TensorProduct
open scoped TensorProduct
variable {A C D V : Type} [CommRing A] [CommRing C] [CommRing D] [Algebra D A] [Algebra D C]
  [AddCommGroup V] [Module D V] {x y f h : A} (U : Enlargement x y f h)
  (ρ : A →ₐ[D] C) (hr : Function.Surjective ρ) (q : A)
  (hq : RingHom.ker ρ.toRingHom = Ideal.span {q})
  (U' : Enlargement (ρ x) (ρ y) (ρ f) (ρ h))
  (V' : Enlargement (ρ f) (ρ h) (ρ x) (ρ y))

include U' V' hr hq in
theorem mod_span (z : H f h) : ∃ a c, z = U.fractions a + q • c := by
  obtain ⟨d,hd⟩ := (U'.invert V').2 (changeBase ρ f h z)
  obtain ⟨a,rfl⟩ := changeBase_onto ρ x y hr d
  have hz : changeBase ρ f h (z - U.fractions a) = 0 := by
    rw [map_sub,changeBase_support ρ x y U U',hd,sub_self]
  obtain ⟨c,hc⟩ := (changeBase_zero ρ f h hr q hq _).mp hz
  exact ⟨a,c,sub_eq_iff_eq_add'.mp hc⟩

include U' V' hr hq in
theorem mod_reflect (a : H x y) :
    (∃ c, U.fractions a = q • c) ↔ (∃ d, a = q • d) := by
  rw [← changeBase_zero ρ f h hr q hq,← changeBase_zero ρ x y hr q hq,
    changeBase_support ρ x y U U',map_eq_zero_iff _ (U'.invert V').1]

theorem mod_tensor (H₀ : ∀ z, ∃ a c, z = U.fractions a + q • c)
    (z : H f h ⊗[D] V) : ∃ u v, z = U.tensor V u + q • v := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    obtain ⟨d,t,rfl⟩ := H₀ a
    refine ⟨d ⊗ₜ[D] w,t ⊗ₜ[D] w,?_⟩
    rw [tensor,AlgebraTensorModule.map_tmul,LinearMap.id_apply,add_tmul,smul_tmul']
  | add u v hu hv =>
    obtain ⟨a,b,rfl⟩ := hu
    obtain ⟨c,d,rfl⟩ := hv
    exact ⟨a+c,b+d,by rw [map_add,smul_add,add_add_add_comm]⟩

end Support.Enlargement
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PrincipalParts Support
attribute [local instance] precisionAlgebra
variable {p : ℕ} [Fact p.Prime] {u v : PadicInt p × PadicInt p} (h : area u v ≠ 0) (a : ℕ)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "q" => reduceSeries p a
local notation "f" => direction u
local notation "g" => direction v
local notation "U" => axial_enlargement u v

include h

theorem axial_mod :
    (∀ z, ∃ d c, z = (U).fractions d + (p:A)^a • c) ∧
    (∀ d, (∃ c, (U).fractions d = (p:A)^a • c) ↔ (∃ c, d = (p:A)^a • c)) := by
  have hs : Enlargement (q (X false)) (q (X true)) (q f) (q g) ∧
      Enlargement (q f) (q g) (q (X false)) (q (X true)) := by
    change Enlargement (map _ _) (map _ _) _ _ ∧ Enlargement _ _ (map _ _) (map _ _)
    simp only [map_X]
    exact same_special_support h a
  have hk : RingHom.ker (q).toRingHom = Ideal.span {(p:A)^a} := precision_kernel p a
  exact ⟨(U).mod_span (q) (reduceSeries_onto p a) _ hk hs.1 hs.2,
    (U).mod_reflect (q) (reduceSeries_onto p a) _ hk hs.1 hs.2⟩

end PlaneDiagonal
end
