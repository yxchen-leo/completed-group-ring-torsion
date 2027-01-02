module

public import LaurentDescent
public import LeadingRow
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.MvPowerSeries.Ideal

/-!
A punctured integral plane curve with nonzero defining prime is
finite over a surviving parameter. Weierstrass preparation supplies
a finite module and clearing denominators gives the degree bound
needed for descent in its fraction field.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open Module

theorem degree_bound (R S L K : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field L] [Field K] [Algebra R S] [Module.Finite R S] [Algebra S K] [IsFractionRing S K]
    [Algebra R L] [IsFractionRing R L] [Algebra L K]
    (he : ∀ r : R, algebraMap L K (algebraMap R L r) = algebraMap S K (algebraMap R S r))
    (x : K) : ¬ LinearIndependent L (fun i : Fin (finrank R S + 1) => x ^ (i:ℕ)) := by
  let d := finrank R S
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective S x
  have hbn : algebraMap S K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (nonZeroDivisors.ne_zero hb)
  let z := fun i : Fin (d+1) => a ^ (i:ℕ) * b ^ (d-(i:ℕ))
  have hz (i : Fin (d+1)) :
      algebraMap S K (z i) = (x ^ (i:ℕ)) * (algebraMap S K b)^d := by
    have hi : (i:ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
    dsimp only [z]
    rw [map_mul,map_pow,map_pow,← hab,div_pow,
      show (algebraMap S K b)^d = (algebraMap S K b)^(i:ℕ) * (algebraMap S K b)^(d-(i:ℕ)) by
        rw [← pow_add,Nat.add_sub_of_le hi],← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hbn)]
  intro h
  have hli : LinearIndependent R z := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    apply IsFractionRing.injective R L
    rw [map_zero]
    refine Fintype.linearIndependent_iff.mp h (fun j => algebraMap R L (c j)) ?_ i
    apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero d hbn)
    have ht := congrArg (algebraMap S K) hc
    simp only [map_sum,Algebra.smul_def,map_mul,hz,map_zero] at ht
    simpa only [Finset.sum_mul,Algebra.smul_def,he,mul_assoc] using ht
  have hu := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hu
  exact Nat.not_succ_le_self d hu

variable {k : Type} [Field k]
open PowerSeries
local notation "O" => PowerSeries k
local notation "T" => PowerSeries (PowerSeries k)

theorem regular_reduction {g : T} (hg : ¬ C X ∣ g) :
    PowerSeries.map (IsLocalRing.residue O) g ≠ 0 := by
  intro he
  have he' : g ∈ RingHom.ker (MvPowerSeries.map (σ := Unit) (IsLocalRing.residue O)) := he
  rw [MvPowerSeries.ker_map_of_fg _ (IsNoetherian.noetherian _),IsLocalRing.ker_residue,
    maximalIdeal_eq_span_X,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at he'
  exact hg he'

attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries in
theorem finite_curve {B : Type} [CommRing B] [Algebra (PowerSeries k) B]
    (f : T →ₐ[O] B) (hf : Function.Surjective f)
    (g : T) (hg : ¬ C X ∣ g) (hk : f g = 0) : Module.Finite O B := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
    rw [maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨u,v,hw⟩ := exists_isWeierstrassFactorization (regular_reduction hg)
  let := hw.isDistinguishedAt.monic.finite_quotient
  let q := hw.algEquivQuotient
  have hle : Ideal.span {g} ≤ RingHom.ker f :=
    (Ideal.span_singleton_le_iff_mem _).mpr hk
  let t := Ideal.Quotient.liftₐ (Ideal.span {g}) f (fun _ h => hle h)
  refine Module.Finite.of_surjective (t.comp q.toAlgHom).toLinearMap ?_
  intro x
  obtain ⟨y,hy⟩ := hf x
  refine ⟨q.symm (Ideal.Quotient.mk _ y),?_⟩
  change t (q (q.symm _)) = x
  rw [q.apply_symm_apply]
  exact hy

theorem inject_X {B : Type} [CommRing B] [IsDomain B] (f : O →+* B) (h : f X ≠ 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro t ht
  by_contra hn
  apply ((isUnit_divided_by_X_pow_order hn).map f).ne_zero
  rw [← X_pow_order_mul_divXPowOrder (f := t),map_mul,map_pow] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ h)

attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries in
theorem finite_curve_map {B : Type} [CommRing B] (f : T →+* B) (hf : Function.Surjective f)
    (g : T) (hg : ¬ C X ∣ g) (hk : f g = 0) :
    let _ := (f.comp C).toAlgebra
    Module.Finite O B := by
  let _ := (f.comp C).toAlgebra
  let t : T →ₐ[O] B := { f with
    commutes' := fun a => by
      change f (C (algebraMap O O a)) = f (C a)
      rfl }
  exact finite_curve t hf g hg hk

def twoVariables (k : Type) [Field k] : MvPowerSeries Bool k ≃ₐ[k] PowerSeries (PowerSeries k) :=
  let e : Bool ≃ Option Unit :=
    ⟨(fun b => if b then none else some ()),(fun j => j.isNone),
      fun b => by cases b <;> rfl,fun j => by cases j <;> rfl⟩
  (MvPowerSeries.renameEquiv k e).trans (MvPowerSeries.optionEquivLeft Unit k)

theorem inner_axis :
    twoVariables k (MvPowerSeries.X false) = C X := by
  let e := fun b : Bool => if b then none else some ()
  have he : MvPowerSeries.rename e (MvPowerSeries.X false : MvPowerSeries Bool k) =
      MvPowerSeries.X (some ()) := MvPowerSeries.rename_X e false
  change MvPowerSeries.optionEquivLeft Unit k (MvPowerSeries.rename e _) = _
  rw [he,MvPowerSeries.optionEquivLeft_X_some]
  rfl

theorem local_parameter (P : Ideal (MvPowerSeries Bool k)) [P.IsPrime]
    (hne : P ≠ ⊥) (hx : MvPowerSeries.X false ∉ P) :
    ∃ f : PowerSeries k →+* MvPowerSeries Bool k ⧸ P, Function.Injective f ∧
      (let _ := f.toAlgebra
       Module.Finite (PowerSeries k) (MvPowerSeries Bool k ⧸ P)) := by
  let e := twoVariables k
  let f := (Ideal.Quotient.mk P).comp e.symm.toRingEquiv.toRingHom
  have hn : f (C X) ≠ 0 := by
    rw [← inner_axis]
    change Ideal.Quotient.mk P (e.symm (e _)) ≠ 0
    rw [e.symm_apply_apply,Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  refine ⟨f.comp C,inject_X _ hn,?_⟩
  obtain ⟨a,ha,han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n,g,rfl,hg⟩ := PlaneDiagonal.split_axis false han
  have hgi : g ∈ P := (Ideal.IsPrime.mem_or_mem inferInstance ha).resolve_left
    (fun h => hx (Ideal.IsPrime.mem_of_pow_mem inferInstance n h))
  refine finite_curve_map f ((Ideal.Quotient.mk_surjective (I := P)).comp e.symm.surjective)
    (e g) ?_ ?_
  · rw [← inner_axis]
    exact fun h => hg ((map_dvd_iff e).mp h)
  change Ideal.Quotient.mk P (e.symm (e g)) = 0
  rw [e.symm_apply_apply,Ideal.Quotient.eq_zero_iff_mem]
  exact hgi

variable (p : ℕ) [hp : Fact p.Prime]

theorem plane_core (P : Ideal (MvPowerSeries Bool (ZMod p))) [P.IsPrime]
    (hne : P ≠ ⊥) (hx : MvPowerSeries.X false ∉ P)
    (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K]
    [Algebra (MvPowerSeries Bool (ZMod p) ⧸ P) K]
    [IsFractionRing (MvPowerSeries Bool (ZMod p) ⧸ P) K]
    (x : K) (hx' : ∀ m : ℕ, ∃ y, y ^ (p^m) = x) : IsAlgebraic (ZMod p) x := by
  let R := PowerSeries (ZMod p)
  let S := MvPowerSeries Bool (ZMod p) ⧸ P
  let L := LaurentSeries (ZMod p)
  obtain ⟨f,hf,ht⟩ := local_parameter P hne hx
  let _ := f.toAlgebra
  let h := (IsFractionRing.injective S K).comp hf
  let j : L →+* K := IsFractionRing.lift (g := (algebraMap S K).comp f) h
  let _ := j.toAlgebra
  exact core p (finrank R S)
    (degree_bound R S L K (fun r => IsFractionRing.lift_algebraMap
      (K := L) (g := (algebraMap S K).comp f) h r)) x hx'

end CurveDescent
end
