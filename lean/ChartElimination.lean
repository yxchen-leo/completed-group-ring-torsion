module

public import OpenSpecialization
public import OpenBoundary
public import IndependentElimination
public import ExactAxes
public import LowCoordinates

/-!
Elimination on the punctured plane. Regularity of the two entries
gives a bijection on H₁, with both charts and the overlap prescribed
at each stage, over the integral ring and at every finite precision.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal.ComplexMap
open PlaneKoszul Support
variable {R S P V : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
    [AddCommGroup V] [Module S V]
    {f : R →+* S} {d : P →ₗ[R] R} {δ : V →ₗ[S] S} (π : ComplexMap f d δ)
local notation "L" => (⋀[R]^2 P)
local notation "W" => (⋀[S]^2 V)
local notation "K" => low d
local notation "K'" => low δ
variable (x y : R)

def projectOne : (P × P × L) →ₛₗ[f] (V × V × W) where
  toFun z := (π.one.map z.1,π.one.map z.2.1,π.two.map z.2.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Prod.ext (π.one.smul _ _) (Prod.ext (π.one.smul _ _) (π.two.smul _ _))

theorem project_shift (i : ℕ) (z : P × P × L) :
    π.projectOne (shift x y i z) = shift (f x) (f y) i (π.projectOne z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change π.one.map (x^i • z.1) = (f x)^i • π.one.map z.1
    rw [π.one.smul,map_pow]
  · change π.one.map (y^i • z.2.1) = (f y)^i • π.one.map z.2.1
    rw [π.one.smul,map_pow]
  change π.two.map ((x*y)^i • z.2.2) = (f x*f y)^i • π.two.map z.2.2
  rw [π.two.smul,map_pow,map_mul]

theorem discard_test (i : ℕ) (u v : P) (w : L) :
    (u,v,w) ∈ (K).discarded x y 0 i ↔ ∃ a b : L,
      differential d a = u ∧ differential d b = v ∧ x^i • b - y^i • a - w ∈ third d := by
  constructor
  · intro h
    obtain ⟨_,⟨⟨a,b,c⟩,rfl⟩,_,⟨t,rfl⟩,h⟩ := Submodule.mem_sup.mp h
    rw [LinearMap.lsmul_apply,zero_smul,add_zero] at h
    change (differential d a,differential d b,x^i • b - y^i • a - c.val) = (u,v,w) at h
    rw [Prod.mk.injEq,Prod.mk.injEq] at h
    exact ⟨a,b,h.1,h.2.1,by rw [← h.2.2,sub_sub_cancel];exact c.property⟩
  rintro ⟨a,b,rfl,rfl,h⟩
  refine Submodule.mem_sup_left ⟨(a,b,⟨_,h⟩),Prod.ext rfl (Prod.ext rfl ?_)⟩
  exact sub_sub_cancel _ _

variable {π} (H : π.Exact)
  (hr : ∀ w, differential d w = 0 → π.two.map w ∈ third δ → w ∈ third d)

include H hr in
theorem chart_bijection : Low.Specializes (K) (K') x y 0 f π.projectOne := by
  refine ⟨?_,π.project_shift x y,?_,?_⟩
  · rintro i ⟨u,v,w⟩ h
    rw [Low.near_zero] at h
    obtain ⟨a,b,c,hc,rfl,rfl,rfl⟩ :=
      H.lift_cycle (x^i) (y^i) 0 (u:=u) (v:=v) (w:=w)
        (by rw [map_pow,map_pow,map_zero];exact h)
    exact ⟨(a,b,c),(Low.near_zero _ _ _ _ _).mpr hc,rfl⟩
  · rintro i ⟨u,v,w⟩ h
    rw [Low.near_zero] at h ⊢
    have hx := π.send_cycle h
    rw [map_pow,map_pow,map_zero] at hx
    exact hx
  rintro i ⟨u,v,w⟩ h
  rw [Low.near_zero] at h
  change d u = x^i • (0:R) ∧ d v = y^i • (0:R) ∧ differential d w = x^i • v - y^i • u at h
  rw [smul_zero,smul_zero] at h
  change (π.one.map u,π.one.map v,π.two.map w) ∈ _ ↔ _
  rw [discard_test,discard_test]
  constructor
  · rintro ⟨r,s,hu,hv,hw⟩
    obtain ⟨a,ha,rfl⟩ := H.second u r h.1 hu
    obtain ⟨b,hb,rfl⟩ := H.second v s h.2.1 hv
    refine ⟨a,b,ha,hb,hr _ ?_ ?_⟩
    · rw [map_sub,map_sub,map_smul,map_smul,ha,hb,h.2.2,sub_self]
    rw [map_sub,map_sub,π.two.smul,π.two.smul,map_pow,map_pow]
    exact hw
  rintro ⟨a,b,rfl,rfl,hw⟩
  refine ⟨_,_,π.commute a,π.commute b,?_⟩
  have hh := π.preserves hw
  rwa [map_sub,map_sub,π.two.smul,π.two.smul,map_pow,map_pow] at hh

def OpenEquiv (π : ComplexMap f d δ) (x y : R) : Prop :=
  ∃ g : (K).OpenOne x y 0 →ₛₗ[f] (K').OpenOne (f x) (f y) 0,
    Function.Bijective g ∧ ∀ i (z : (K).near x y 0 i),
      ∃ w : (K').near (f x) (f y) 0 i, w.val = π.projectOne z.val ∧
        g ((K).oneAt x y 0 i (Submodule.Quotient.mk z)) =
          (K').oneAt (f x) (f y) 0 i (Submodule.Quotient.mk w)

include H hr in
theorem on_punctured : π.OpenEquiv x y := by
  let E := chart_bijection x y H hr
  obtain ⟨g,hg,h⟩ := E.bijective
  exact ⟨g,hg,fun i z => ⟨E.raw i z,rfl,h i z⟩⟩

end SeriesLocal.ComplexMap
end

noncomputable section
namespace KoszulExterior
variable {R S U V : Type} [CommRing R] [CommRing S] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module S V] {Z B : Submodule R U} {Z' B' : Submodule S V}
    {q : R →+* S} {f : U →ₛₗ[q] V}

theorem Induces.reflect (h : Induces Z B Z' B' f) {z : U} (hz : z ∈ Z) (hb : f z ∈ B') :
    z ∈ B := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨ha,ht⟩ := he ⟨z,hz⟩
  have h₀ : classOf Z B ⟨z,hz⟩ = 0 := by
    apply hg.1
    rw [ht,map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hb
  have hz' : (⟨z,hz⟩ : Z) ∈ B.comap Z.subtype :=
    (Submodule.Quotient.mk_eq_zero (B.comap Z.subtype)).mp h₀
  exact hz'

end KoszulExterior
end

noncomputable section
namespace SeriesLocal.Axes
open KoszulExterior PlaneKoszul RingTheory.Sequence Support
variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I]
    (f : R →+* S) (a : Bool ⊕ I → R) (hz : ∀ i : Bool, f (a (.inl i)) = 0)
local notation "π" => SeriesLocal.Axes.drop f a hz
local notation "U" => (Bool ⊕ I → R)
local notation "L" => (⋀[R]^2 U)

theorem on_two (w : L) :
    (π).two.map w = KoszulExterior.drop f tail 2 w := by
  induction w using PlaneKoszul.induction with
  | pure u v =>
    rw [(π).wed_map,KoszulExterior.drop,LinearMap.comp_apply,wed,wed,
      exteriorPower.map_apply_ιMulti,send_pure]
    congr 1
    funext i
    fin_cases i <;> rfl
  | zero => rw [map_zero,map_zero]
  | add _ _ hu hv => rw [map_add,map_add,hu,hv]
  | smul r _ hu => rw [(π).two.smul,map_smulₛₗ,hu]

theorem reflects_two (h : Quasi f a) (w : L) (hw : differential (form a) w = 0)
    (hb : (π).two.map w ∈ third (form (data f a))) : w ∈ third (form a) := by
  rw [on_two,third_eq] at hb
  rw [third_eq]
  refine (h 2).reflect ?_ hb
  change boundary (form a) 1 w = 0
  rw [lower_two,hw,map_zero]

theorem eliminate_on_open (he : IsWeaklyRegular R [a (.inl false),a (.inl true)])
    (ho : Function.Surjective f)
    (hq : ∀ z, f z = 0 → z ∈ multiples R (a (.inl false)) (a (.inl true))) (x y : R) :
    (π).OpenEquiv x y :=
  ComplexMap.on_punctured x y (exact_drop hz ho hq (regular_iff.mp he).2)
    (reflects_two f a hz (quasi f a he ho hz hq))

end SeriesLocal.Axes
end

noncomputable section
namespace SeriesLocal.Axes
open RingTheory.Sequence Support
variable {R I : Type} [CommRing R] [Fintype I] (a : Bool ⊕ I → R)

omit [Fintype I] in
theorem axes_zero (i : Bool) : Ideal.Quotient.mk (balanced a) (a (.inl i)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by cases i <;> simp)

def OpenQuasi : Prop :=
  ∀ x y, (drop (Ideal.Quotient.mk (balanced a)) a (axes_zero a)).OpenEquiv x y

theorem open_quasi (he : IsWeaklyRegular R [a (.inl false),a (.inl true)]) : OpenQuasi a := by
  refine eliminate_on_open _ a (axes_zero a) he Ideal.Quotient.mk_surjective ?_
  intro t ht
  exact (multiple_ideal t).mpr (Ideal.Quotient.eq_zero_iff_mem.mp ht)

end SeriesLocal.Axes
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries DiagonalRegular SeriesLocal RingTheory.Sequence PlaneAlgebra

variable {p : ℕ} [Fact p.Prime] {I : Type}
  (b : Bool ⊕ I → PadicInt p × PadicInt p)
  (h : area (b (.inl false)) (b (.inl true)) ≠ 0)
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "v" => (Multiplicative.ofAdd ∘ b)
local notation "ρ" a => PadicInt.toZModPow (p:=p) a
local notation "χ" a => MonoidHom.comp (RingHom.toMonoidHom
  (MvPowerSeries.map (σ:=Bool) (PadicInt.toZModPow (p:=p) a))) (charHom p)

include h

variable [Fintype I]

theorem punctured_integral_pair : Axes.OpenQuasi (ratio D (charHom p) ∘ v) :=
  Axes.open_quasi _ (regular_integral_pair b h)

theorem punctured_finite_pair (a : ℕ) :
    Axes.OpenQuasi (ratio (ZMod (p^a)) (χ a) ∘ v) :=
  Axes.open_quasi _ (regular_finite_pair b h a)

end PlaneDiagonal
end
