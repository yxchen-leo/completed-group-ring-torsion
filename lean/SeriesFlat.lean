module

public import CharacterEvaluation
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Flat polynomial base change and coordinate cancellation
-/

@[expose] public section

namespace PlaneAlgebra
noncomputable section
open scoped TensorProduct
open AllOrders OMA.S_mo_300445
variable (B : Type) [CommRing B] (σ : Type) [Finite σ]

abbrev Both (σ B : Type) [CommRing B] :=
  MvPowerSeries σ B ⊗[MvPolynomial σ B] MvPowerSeries σ B

theorem flat_series [IsNoetherianRing B] :
    Module.Flat (MvPolynomial σ B) (MvPowerSeries σ B) :=
  Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ B).toLinearEquiv

theorem flat_both [IsNoetherianRing B] :
    Module.Flat (MvPowerSeries σ B) (Both σ B) :=
  letI := flat_series B σ
  inferInstance

omit [Finite σ] in
theorem regular_monomial (m : σ →₀ ℕ) :
    IsSMulRegular (MvPowerSeries σ B) (MvPowerSeries.monomial m (1 : B)) :=
  fun {a b} h => MvPowerSeries.ext fun n =>
    (one_mul _).symm.trans ((MvPowerSeries.coeff_add_monomial_mul m n a 1).symm.trans
      ((congrArg (MvPowerSeries.coeff (m+n)) h).trans
        ((MvPowerSeries.coeff_add_monomial_mul m n b 1).trans (one_mul _))))

omit [Finite σ] in
theorem regular_power (s : σ) (n : ℕ) :
    IsSMulRegular (MvPowerSeries σ B) ((MvPowerSeries.X s : MvPowerSeries σ B)^n) :=
  (MvPowerSeries.X_pow_eq (R := B) s n).symm ▸ regular_monomial B σ (Finsupp.single s n)

def first : MvPowerSeries σ B →+* Both σ B :=
  algebraMap (MvPowerSeries σ B) (Both σ B)

def second : MvPowerSeries σ B →+* Both σ B :=
  (Algebra.TensorProduct.includeRight (R := MvPolynomial σ B)).toRingHom

omit [Finite σ] in
theorem on_polynomial (f : MvPolynomial σ B) :
    first B σ f = second B σ f :=
  (Algebra.TensorProduct.includeLeft (S := MvPolynomial σ B) (A := MvPowerSeries σ B)
    (R := MvPolynomial σ B) (B := MvPowerSeries σ B) |>.commutes f).trans
    (Algebra.TensorProduct.includeRight.commutes f).symm

omit [Finite σ] in
theorem on_variable (s : σ) :
    first B σ (MvPowerSeries.X s) = second B σ (MvPowerSeries.X s) := by
  simpa only [MvPolynomial.coe_X] using on_polynomial B σ (MvPolynomial.X s)

omit [Finite σ] in
theorem on_scalar (b : B) :
    first B σ (MvPowerSeries.C b) = second B σ (MvPowerSeries.C b) := by
  simpa only [MvPolynomial.coe_C] using on_polynomial B σ (MvPolynomial.C b)

theorem cancel_power [IsNoetherianRing B] (s : σ) (n : ℕ) :
    IsSMulRegular (Both σ B) ((first B σ (MvPowerSeries.X s))^n) :=
  letI := flat_both B σ
  (map_pow (first B σ) (MvPowerSeries.X s) n) ▸
    (regular_power B σ s n).of_flat (S := Both σ B)

def HasAxisJets {σ B : Type} [CommRing B] (s : σ) (a : MvPowerSeries σ B) : Prop :=
  ∀ n : ℕ, ∃ P : MvPolynomial σ B, (MvPowerSeries.X s)^n ∣ a - (P : MvPowerSeries σ B)

omit [Finite σ] in
theorem jet_difference {s : σ} {a : MvPowerSeries σ B} (h : HasAxisJets s a) (n : ℕ) :
    first B σ (MvPowerSeries.X s)^n ∣ first B σ a - second B σ a := by
  obtain ⟨P,u,hu⟩ := h n
  refine ⟨first B σ u - second B σ u, ?_⟩
  rw [sub_eq_iff_eq_add.mp hu, map_add, map_add, on_polynomial, add_sub_add_right_eq_sub,
    map_mul, map_mul, map_pow, map_pow, on_variable, mul_sub]

structure Division {E : Type} [CommRing E] (x a : E) where
  value : ℕ → E
  at_power : ∀ n, x^n * value n = a
  step : ∀ n, x * value (n+1) = value n
  unique : ∀ n b, x^n * b = a → b = value n

def divide {E : Type} [CommRing E] (x a : E) (hx : ∀ n : ℕ, IsSMulRegular E (x^n))
    (ha : ∀ n : ℕ, x^n ∣ a) : Division x a where
  value n := (ha n).choose
  at_power n := (ha n).choose_spec.symm
  step n := hx n ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * (ha (n+1)).choose) (pow_succ x n).symm).trans
      ((ha (n+1)).choose_spec.symm.trans (ha n).choose_spec)))
  unique n _ h := hx n (h.trans (ha n).choose_spec)

def jet_division [IsNoetherianRing B] {s : σ} {a : MvPowerSeries σ B}
    (h : HasAxisJets s a) (b : Both σ B) :
    Division (first B σ (MvPowerSeries.X s)) ((first B σ a - second B σ a)*b) :=
  divide _ _ (cancel_power B σ s) (fun n => dvd_mul_of_dvd_left (jet_difference B σ h n) b)

theorem axis_unique [IsNoetherianRing B] {s : σ} {a : MvPowerSeries σ B}
    (h : HasAxisJets s a) (b : Both σ B) (n : ℕ) :
    ∃! w, (first B σ (MvPowerSeries.X s))^n * w = (first B σ a - second B σ a)*b :=
  let d := jet_division B σ h b
  ⟨d.value n,d.at_power n,d.unique n⟩

variable {E : Type} [CommRing E] {x y r t u v : E}

/-- The entry of Section 2.2 with the actual integral divisions. -/
def entry (P : Division x r) (Q : Division x t)
    (S : Division y u) (T : Division y v) (g h : E) (i j : ℕ) : E :=
  x^i * ((P.value i)^2*T.value j*g - (Q.value i)^2*S.value j*h)

theorem next_x (P : Division x r) (Q : Division x t)
    (S : Division y u) (T : Division y v) (g h : E) (i j : ℕ) :
    x * entry P Q S T g h (i+1) j = entry P Q S T g h i j := by
  simp only [entry, ← P.step i, ← Q.step i, pow_succ x i]
  ring

theorem next_y (P : Division x r) (Q : Division x t)
    (S : Division y u) (T : Division y v) (g h : E) (i j : ℕ) :
    y * entry P Q S T g h i (j+1) = entry P Q S T g h i j := by
  simp only [entry, ← S.step j, ← T.step j]
  ring

theorem completion_zero (I : Ideal E) (hx : x ∈ I) (d : Division x r) :
    AdicCompletion.of I E r = 0 :=
  AdicCompletion.ext fun n => (Submodule.Quotient.mk_eq_zero _).mpr
    ((d.at_power n) ▸ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hx n)
      (show d.value n ∈ (⊤ : Submodule E E) from trivial) :
      x^n * d.value n ∈ (I^n • (⊤ : Submodule E E))))

omit [Finite σ] in
theorem scalar_regular [IsAddTorsionFree B] (n : ℕ) (hn : n ≠ 0) :
    IsSMulRegular (MvPowerSeries σ B) (n : MvPowerSeries σ B) :=
  fun {a b} h => MvPowerSeries.ext fun i =>
    IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
      ((map_nsmul (MvPowerSeries.coeff i) n a).symm.trans
        ((congrArg (MvPowerSeries.coeff i) ((nsmul_eq_mul n a).trans
          (h.trans (nsmul_eq_mul n b).symm))).trans (map_nsmul _ _ _)))

theorem both_torsion_free [IsAddTorsionFree B] [IsNoetherianRing B] :
    IsAddTorsionFree (Both σ B) :=
  letI := flat_both B σ
  ⟨fun {n} hn {a b} _ h =>
    let e : IsSMulRegular (Both σ B) (n : Both σ B) :=
      (map_natCast (first B σ) n) ▸ (scalar_regular B σ n hn).of_flat (S := Both σ B)
    e ((nsmul_eq_mul n a).symm.trans (h.trans (nsmul_eq_mul n b)))⟩

end

end PlaneAlgebra
