module

public import DiagonalBoundary
public import PuncturedSurjection
public import FullNaturality

/-!
Naturality of the connecting map on the actual reduced complex.
A surjective map on first open homology carries the image description
to all reduced coefficients, without assuming the line sum saturated.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

theorem connect_range {M N : Type} (a : K.LocalHomology x y → M)
    (ha : Function.Surjective a) (b : N → M)
    (H : ∀ z, (∃ t, b t = a z) ↔ K.bottom x y z = 0) :
    Set.range (a ∘ K.connect x y) = Set.range b := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact (H _).mpr ((K.bottom_kernel x y _).mpr ⟨t,rfl⟩)
  intro hz
  obtain ⟨u,rfl⟩ := ha z
  obtain ⟨v,hv⟩ := (K.bottom_kernel x y u).mp ((H u).mp hz)
  exact ⟨v,congrArg a hv⟩

end Support.Low
end

noncomputable section
namespace PlaneDiagonal
open PrincipalParts Module TensorProduct
open scoped TensorProduct
variable {D A C V : Type} [CommRing D] [CommRing A] [CommRing C]
  [Algebra D A] [Algebra D C] [AddCommGroup V] [Module D V]

def fromRelations (x y : A) (N : Submodule D V) : H x y ⊗[D] N →ₗ[D] H x y ⊗[D] V :=
  TensorProduct.map LinearMap.id N.subtype

theorem reduce_relations (q : A →ₐ[D] C) (x y : A) (N : Submodule D V)
    (z : H x y ⊗[D] N) :
    reduceTensor q x y V (fromRelations x y N z) =
      fromRelations (q x) (q y) N (reduceTensor q x y N z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t v => simp only [fromRelations,reduceTensor,map_tmul,LinearMap.id_apply]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem reduce_range (q : A →ₐ[D] C) (x y : A) (N : Submodule D V)
    (ho : Function.Surjective q) {M M' : Type} (f : M → H x y ⊗[D] V)
    (g : M' → H (q x) (q y) ⊗[D] V) (u : M → M') (hu : Function.Surjective u)
    (he : ∀ z, g (u z) = reduceTensor q x y _ (f z))
    (hr : Set.range f = Set.range (fromRelations x y N)) :
    Set.range g = Set.range (fromRelations (q x) (q y) N) := by
  rw [← hu.range_comp g,show g ∘ u = reduceTensor q x y V ∘ f from
    funext he,Set.range_comp,hr,← Set.range_comp,show reduceTensor q x y V ∘ fromRelations x y N =
    fromRelations (q x) (q y) N ∘ reduceTensor q x y N from funext (reduce_relations q x y N),
    (reduceTensor_onto (V:=↥N) q x y ho).range_comp]

end PlaneDiagonal
end

noncomputable section
namespace KoszulExterior
open PlaneKoszul Support
variable {R S I M N : Type} [CommRing R] [CommRing S]
  {f : R →+* S} {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S}
  {x y : R} {x' y' : S}

theorem OpenSurjection.values (h : OpenSurjection d d' x y x' y' f)
    (a : (low d).OpenOne x y 0 → M) (b : (low d').OpenOne x' y' 0 → N) (c : M → N)
    (H : ∀ i (w : (low d).near x y 0 i) (v : (low d').near x' y' 0 i),
      v.val.2.2 = send f 2 w.val.2.2 →
      b ((low d').oneAt x' y' 0 i (Submodule.Quotient.mk v)) =
        c (a ((low d).oneAt x y 0 i (Submodule.Quotient.mk w)))) :
    ∃ u : (low d).OpenOne x y 0 →ₛₗ[f] (low d').OpenOne x' y' 0,
      Function.Surjective u ∧ ∀ z, b (u z) = c (a z) := by
  obtain ⟨u,hu,hv⟩ := h
  refine ⟨u,hu,?_⟩
  intro z
  obtain ⟨i,w,rfl⟩ := (low d).one_rep x y 0 z
  obtain ⟨v,he,ht⟩ := hv i w
  rw [ht]
  exact H i w v (congrArg (fun t => t.2.2) he)

end KoszulExterior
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


namespace FullComparison
variable {C : Type} [CommRing C] [Algebra D (MvPowerSeries Bool C)]
  (q : MvPowerSeries Bool B →ₐ[D] MvPowerSeries Bool C) (r : Full B →+* Full C)
  (comm : ∀ t, q (fullMap B t) = fullMap C (r t))
  {d' : (J → Full C) →ₗ[Full C] Full C}
local notation "A" => MvPowerSeries Bool C
local notation "R" => Full C
local notation "l'" => lft C (MvPowerSeries Bool C)

namespace Coordinates
variable (X : Coordinates b g d f h) (Y : Coordinates b g d' (q f) (q h))
  (hg : ∃ u : W →ₗ[D] V, u.comp g = LinearMap.id)
  (H₀ : OpenSurjection d d' (lft B (MvPowerSeries Bool B) f) (lft B (MvPowerSeries Bool B) h)
    (lft C (MvPowerSeries Bool C) (q f)) (lft C (MvPowerSeries Bool C) (q h)) r)
open PlaneKoszul
local notation "K" => low d
local notation "K'" => low d'

include comm X Y hg H₀

theorem commutes :
    ∃ u : (K).OpenOne (fl f) (fl h) 0 →ₛₗ[r] (K').OpenOne (l' (q f)) (l' (q h)) 0,
      Function.Surjective u ∧ ∀ z, Y.delta (u z) = reduceTensor q f h _ (X.delta z) := by
  refine H₀.values X.delta Y.delta (reduceTensor q f h _) ?_
  intro i w v h₂
  have h₅ := congrArg (reduceTensor q f h (↥(⋀[D]^2 W))) (X.delta_at i w)
  have ht := read_reduced (f:=f) (h:=h) (n:=2) q r comm b i w.val.2.2
  have hj := congrArg (readTop (q f) (q h) (fullMap C) (b.exteriorPower 2)
    ((Pi.basisFun R J).exteriorPower 2) i) h₂
  have h₆ := reduceTensor_inclusion q f h 2 g
    (X.delta ((K).oneAt (fl f) (fl h) 0 i (Submodule.Quotient.mk w)))
  exact onExterior_inj (q f) (q h) 2 g hg.choose hg.choose_spec
    ((Y.delta_at i v).trans (hj.trans (ht.symm.trans (h₅.symm.trans h₆))))

theorem image (L : Submodule D (⋀[D]^2 V)) (ho : Function.Surjective q)
    (hr : Set.range X.delta = Set.range (fromRelations f h L)) :
    Set.range Y.delta = Set.range (fromRelations (q f) (q h) L) := by
  let t := commutes q r comm X Y hg H₀
  exact reduce_range q f h L ho X.delta Y.delta t.choose t.choose_spec.1 t.choose_spec.2 hr

end Coordinates
end FullComparison
end PlaneDiagonal
end
