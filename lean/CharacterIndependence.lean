module

public import PrimitiveDirections

/-!
Independence on the special fiber. Pick one coefficient in a finite
group quotient that separates its index from the remainder of the
support. Integer independence of the indexing vectors then implies
algebraic independence by expansion in monomials.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open AllOrders PlaneAlgebra Filter MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "U" => PadicInt p × PadicInt p

theorem grid_separates {u v : Plane p} (h : u ≠ v) :
    ∀ᶠ n in atTop, u⁻¹ * v ∉ grid n := by
  have he (x : D) (hx : ∀ n, x ∈ vecIdeal n) : x = 0 := by
    have h₁ : x ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal D ^ n := by
      rw [Submodule.mem_iInf]
      intro n
      rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow]
      exact hx n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at h₁
    exact Ideal.mem_bot.mp h₁
  have hn : ∃ n, u⁻¹ * v ∉ grid n := by
    by_contra! hh
    have h₁ : (u⁻¹ * v).toAdd = 0 :=
      Prod.ext (he _ fun n => (hh n).1) (he _ fun n => (hh n).2)
    exact h (inv_mul_eq_one.mp (show u⁻¹ * v = 1 from h₁))
  obtain ⟨n,hn⟩ := hn
  exact (eventually_ge_atTop n).mono fun _ h' hg => hn (grid_mono h' hg)

abbrev AtGrid (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  Plane p ⧸ (grid (p:=p) n).toSubgroup

def pick (n : ℕ) (x : Plane p) : Complete p →ₗ[D] D where
  toFun z := ((z.val (grid n)).coeff (x : AtGrid p n))
  map_add' z w := by
    change ((z.val (grid n) + w.val (grid n)).coeff _) = _
    rw [MonoidAlgebra.coeff_add,Finsupp.add_apply]
  map_smul' a z := by
    change ((a • z.val (grid n)).coeff _) = _
    rw [MonoidAlgebra.coeff_smul,Finsupp.smul_apply]
    rfl

theorem pick_self (n : ℕ) (x : Plane p) : pick n x (ge x) = 1 :=
  Finsupp.single_eq_same

theorem pick_other (n : ℕ) (x y : Plane p) (h : x⁻¹ * y ∉ grid n) :
    pick n x (ge y) = 0 :=
  Finsupp.single_eq_of_ne (show (x : AtGrid p n) ≠ (y : AtGrid p n) from
    fun he => h (QuotientGroup.eq.mp he))

def symbolUnit (x : U) := residue p (unitSeries x)

def read (n : ℕ) (x : U) : A →ₗ[D] D :=
  (pick n (Multiplicative.ofAdd x)).comp (iwasawa p).symm.toLinearMap

theorem read_char (n : ℕ) (x y : U) : read n x (unitSeries y) =
    pick n (Multiplicative.ofAdd x) (ge (Multiplicative.ofAdd y)) := by
  apply congrArg (pick n (Multiplicative.ofAdd x))
  exact (iwasawa p).symm_apply_apply _

theorem read_multiple {f : A} (hf : residue p f = 0) (n : ℕ) (x : U) :
    PadicInt.toZMod (read n x f) = 0 := by
  have h := RingHom.mem_ker.mpr hf
  rw [residue_kernel,Ideal.mem_span_singleton] at h
  obtain ⟨g,rfl⟩ := h
  rw [← nsmul_eq_mul,map_nsmul,map_nsmul,nsmul_eq_mul,CharP.cast_eq_zero _ p,zero_mul]

theorem symbol_independent : LinearIndependent k (symbolUnit (p:=p)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a he x hx
  have ht : ∀ᶠ n in atTop, ∀ y ∈ s, y ≠ x →
      (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y ∉ grid n := by
    apply (eventually_all_finset s).mpr
    intro y _
    by_cases hy : y = x
    · exact Eventually.of_forall fun _ h => (h hy).elim
    exact (grid_separates (Multiplicative.ofAdd.injective.ne (Ne.symm hy))).mono fun _ h _ => h
  obtain ⟨n,hn⟩ := ht.exists
  let c (y : U) : D := (a y).val
  have hc (y : U) : PadicInt.toZMod (c y) = a y :=
    (map_natCast _ _).trans (ZMod.natCast_zmod_val _)
  have h₀ : residue p (∑ y ∈ s, c y • unitSeries y) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) he
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    change residue p (C (c i)) * symbolUnit i = C (a i) * symbolUnit i
    rw [show residue p (C (c i)) = C (PadicInt.toZMod (c i)) from map_C _ _,hc]
  have hw := read_multiple h₀ n x
  simp only [map_sum,map_smul,read_char] at hw
  have hn' (y) (hy : y ∈ s) (h : y ≠ x) : PadicInt.toZMod
      (c y • pick n (Multiplicative.ofAdd x) (ge (Multiplicative.ofAdd y))) = 0 := by
    rw [pick_other n _ _ (hn y hy h),smul_zero,map_zero]
  rw [Finset.sum_eq_single_of_mem x hx hn',pick_self,smul_eq_mul,mul_one,hc] at hw
  exact hw

theorem special_nonzero {u : U} (hu : u ≠ 0) : special u ≠ 0 := by
  have h : symbolUnit u ≠ symbolUnit 0 := symbol_independent.injective.ne hu
  rw [symbolUnit,symbolUnit,unit_zero,map_one] at h
  rwa [special,direction,map_sub,map_one,sub_ne_zero]

variable {T F H I : Type} [CommRing T] [Field F] [Algebra F T] [AddCommGroup H] [Fintype I]

theorem independent_values (χ : Multiplicative H →* T)
    (h : LinearIndependent F (χ ∘ Multiplicative.ofAdd)) {b : I → H}
    (hb : LinearIndependent ℤ b) :
    AlgebraicIndependent F (χ ∘ Multiplicative.ofAdd ∘ b) := by
  classical
  let q (j : I →₀ ℕ) := ∑ i, j i • b i
  have hq : Function.Injective q := by
    intro m n he
    have eq : Fintype.linearCombination ℤ b (fun i => (m i:ℤ)) =
        Fintype.linearCombination ℤ b (fun i => (n i:ℤ)) := by
      simpa only [Fintype.linearCombination_apply,Nat.cast_smul_eq_nsmul] using he
    have heq := linearIndependent_iff_injective_fintypeLinearCombination.mp hb eq
    ext i
    exact Int.ofNat_injective (congrFun heq i)
  have hh := linearIndependent_iff'.mp (h.comp q hq)
  rw [algebraicIndependent_iff]
  intro P hP
  have hsum : ∑ i ∈ P.support, P.coeff i • (χ ∘ Multiplicative.ofAdd ∘ q) i = 0 := by
    have he := congrArg (MvPolynomial.aeval (χ ∘ Multiplicative.ofAdd ∘ b)) P.as_sum
    rw [hP,map_sum] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he.symm
    intro i _
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Algebra.smul_def]
    simp only [Function.comp_apply,q,ofAdd_sum,ofAdd_nsmul,map_prod,map_pow]
  ext i
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hn
  exact hn (hh _ _ hsum i (MvPolynomial.mem_support_iff.mpr hn))

variable {G : Type} [AddCommGroup G] (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))

theorem independent_chars (he : Function.Injective e) (b : Module.Basis I ℤ G) :
    AlgebraicIndependent k (reduced p (letters e) ∘ Multiplicative.ofAdd ∘ b) :=
  independent_values (reduced p (letters e)) (F:=k) (b:=b) (by
    rw [show reduced p (letters e) ∘ Multiplicative.ofAdd = symbolUnit ∘ e from rfl]
    exact symbol_independent.comp _ he) b.linearIndependent

theorem reduced_ne_one {x : G} (hx : e x ≠ 0) :
    reduced p (letters e) (Multiplicative.ofAdd x)⁻¹ ≠ 1 := by
  intro h
  have he : reduced p (letters e) (Multiplicative.ofAdd x) = 1 := by
    have hh := map_mul (reduced p (letters e)) (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd x)⁻¹
    rw [mul_inv_cancel,map_one,h,mul_one] at hh
    exact hh.symm
  exact special_nonzero hx (by
    rw [special,direction,map_sub,map_one,sub_eq_zero]
    exact he)

end PlaneDiagonal
end
