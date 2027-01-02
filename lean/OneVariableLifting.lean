module

public import OneVariableRegular
public import DividedCycles
public import SeriesReduction
public import PuncturedHomology

/-!
Every first cycle modulo p lifts to a cycle over the p-adic coefficient
ring. The proof uses cancellation of x^n in both rings, then cancellation
of p on the tensor before imposing the remaining balancing relations.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open PlaneAlgebra MvPowerSeries SeriesLocal PlaneKoszul
variable {B : Type} [CommRing B] {I : Type} [Fintype I]
    {p : ℕ} [hp : Fact p.Prime]
    (a : Option I → PadicInt p)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "E" => Both Unit D
local notation "F" => Both Unit k
local notation "t" => first D Unit (X ())
local notation "s" => first k Unit (X ())
local notation "d" => remaining a D (symbol p)
local notation "d₀" => remaining a k (symbolMod p)

theorem all_jets (f : MvPowerSeries Unit B) : HasAxisJets () f := by
  intro n
  let j := Finsupp.single () n
  refine ⟨trunc' B j f,X_pow_dvd_iff.mpr fun i hi => ?_⟩
  have hj : i ≤ j := by
    rintro ⟨⟩
    simpa [j] using hi.le
  rw [map_sub,MvPolynomial.coeff_coe,coeff_trunc',ite_eq_left hj,sub_self]

omit [Fintype I] in
theorem entry_divides (i : I) (n : ℕ) : t^n ∣ d i := by
  let z := Multiplicative.ofAdd (a (some i))
  have he : d i =
      (first D Unit (symbol p z) - second D Unit (symbol p z)) * second D Unit (symbol p z⁻¹) := by
    change relation D (symbol p) z = _
    rw [relation,sub_mul,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  rw [he]
  exact dvd_mul_of_dvd_left (jet_difference D Unit (all_jets (symbol p z)) n) _

omit [Fintype I] in
theorem reduction :
    ∃ q : E →+* F, Function.Surjective q ∧ RingHom.ker q = Ideal.span {(p:E)} ∧
      q t = s ∧ q ∘ d = d₀ := by
  obtain ⟨q,hq,hk,hl,hr⟩ := SeriesReduction.both_reduction Unit p
  refine ⟨q,hq,hk,?_,?_⟩
  · rw [hl,SeriesReduction.residue,map_X]
  funext i
  rw [Function.comp_apply,remaining,relation,map_sub,map_mul,map_one,hl,hr]
  rfl

variable [LinearOrder I] (ha : LinearIndependent ℤ a) (hu : a none = 1)
include ha hu

theorem lift_cycles (q : Both Unit (PadicInt p) →+* Both Unit (ZMod p))
    (ho : Function.Surjective q) (hx : q t = s) (he : q ∘ d = d₀)
    (z : I → F) (hz : form d₀ z = 0) :
    ∃ u, form d u = 0 ∧ (vectors q).map u = z := by
  obtain ⟨n,w,hw⟩ := lift_multiple a ha hu z hz
  have he' : q (t^n) = s^n := by rw [map_pow,hx]
  exact lift_divided q ho d (fun i => entry_divides a i n) (cancel_power D Unit () n)
    (by rw [he'];exact cancel_power k Unit () n) w (by rw [he,he',hw])

theorem saturated (b : E) (hb : (p:E) * b ∈ (form d).range) : b ∈ (form d).range := by
  obtain ⟨q,ho,hk,hx,he⟩ := reduction a
  let := both_torsion_free D Unit
  have hp' : IsSMulRegular E (p:E) := by
    intro v w h
    change (p:E) * v = (p:E) * w at h
    rw [← nsmul_eq_mul,← nsmul_eq_mul] at h
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hp.out.ne_zero (add_comm _ _) h
  exact quotient_regular q d hk hp' (by rw [he];exact lift_cycles a ha hu q ho hx he) b hb

theorem zeroth_torsion_free : IsAddTorsionFree (E ⧸ (form d).range) := by
  let N := (form d).range
  let : Algebra D E := ((first D Unit).comp C).toAlgebra
  have hreg : IsSMulRegular (E ⧸ N) (p:E) := by
    intro b c h
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective N b
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective N c
    dsimp only at h
    rw [← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,Submodule.Quotient.eq,
      ← smul_sub,smul_eq_mul] at h
    exact (Submodule.Quotient.eq N).mpr (saturated a ha hu _ h)
  refine ⟨fun {n} hn {u v} _ h => ?_⟩
  have ht := PlaneDiagonal.natRegular (p:=p) hreg (Nat.pos_of_ne_zero hn)
  exact ht (by dsimp only;rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,h])

end CyclicKoszul
end
