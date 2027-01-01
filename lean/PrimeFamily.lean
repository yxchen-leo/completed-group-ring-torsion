module

public import PrimeGrid
public import PrimeEvaluation
public import PrimeGroup
public import TensorUniversal

/-!
The counterexample in every prime characteristic and at every positive exponent.
All statements concern algebraic tensor products.
-/

@[expose] public section

namespace PrimeGrid
open TensorProduct OMA.S_mo_300445

/-- Detect independence in a characteristic-m test ring after lifting an arbitrary
candidate multiple to the source. Surjectivity and the kernel inclusion suffice. -/
theorem lift_independent {S M E : Type} [AddCommGroup S] [AddCommGroup M] [CommRing E]
    (m : ℕ) (hm : 1 < m) (π : S →+ M) (hπ : Function.Surjective π)
    (P : S →+ E) (hp : ∀ {t}, π t = 0 → P t = 0) (hm₀ : (m:E) = 0)
    (x y : E) (z : ℕ × ℕ → S)
    (h₀ : ∀ t, m • π (z t) = 0)
    (hx : ∀ i j, x ^ (i+1) * P (z (i,j)) = 0)
    (hy : ∀ i j, y ^ (j+1) * P (z (i,j)) = 0)
    (hc : ∀ i j (c : ℕ), 0 < c → c < m → c • (x ^ i * y ^ j * P (z (i,j))) ≠ 0) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ M,
      (∀ t, f (Finsupp.single t 1) = π (z t)) ∧ Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w : M, f u ≠ m • w := by
  let g (t : ℕ × ℕ) : ZMod m →+ M :=
    ZMod.lift m ⟨zmultiplesHom M (π (z t)), by
      simpa only [zmultiplesHom_apply, natCast_zsmul] using h₀ t⟩
  have : NeZero m := ⟨(lt_trans Nat.zero_lt_one hm).ne'⟩
  have eval (t : ℕ × ℕ) (c : ZMod m) : g t c = c.val • π (z t) := by
    have hn : ((c.val : ℤ) : ZMod m) = c :=
      (Int.cast_natCast c.val).trans (ZMod.natCast_zmod_val c)
    conv_lhs => rw [← hn]
    simp only [g, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
  have hi (u : (ℕ × ℕ) →₀ ZMod m) (hu : u ≠ 0) (w : M) :
      Finsupp.liftAddHom g u ≠ m • w := by
    obtain ⟨⟨i,j⟩, hmem, hmax⟩ := u.support.exists_max_image (fun t => t.1 + t.2)
      (Finsupp.support_nonempty_iff.mpr hu)
    intro he
    obtain ⟨v,rfl⟩ := hπ w
    have he' : π ((∑ t ∈ u.support, (u t).val • z t) - m • v) = 0 := by
      simp only [Finsupp.liftAddHom_apply,Finsupp.sum,eval] at he
      rw [map_sub,map_sum,map_nsmul,sub_eq_zero]
      simpa only [map_nsmul] using he
    have hh := hp he'
    simp only [map_sub,map_sum,map_nsmul,nsmul_eq_mul,hm₀,zero_mul,sub_zero] at hh
    have h := congrArg (fun e : E => x ^ i * y ^ j * e) hh
    simp only [Finset.mul_sum,← nsmul_eq_mul,mul_smul_comm,mul_zero] at h
    rw [Finset.sum_eq_single_of_mem (i,j) hmem] at h
    · exact hc i j _ (ZMod.val_pos.mpr (Finsupp.mem_support_iff.mp hmem)) (ZMod.val_lt _) h
    rintro ⟨a,b⟩ hab hne
    have hle : a + b ≤ i + j := hmax _ hab
    by_cases ha : a < i
    · rw [mul_comm (x ^ i), mul_assoc, PadicBalance.grid_shift (hx a b) ha, mul_zero, smul_zero]
    have hdiff : ¬(a = i ∧ b = j) := fun h => hne (Prod.ext h.1 h.2)
    have hb : b < j := by omega
    rw [mul_assoc, PadicBalance.grid_shift (hy a b) hb, mul_zero, smul_zero]
  refine ⟨Finsupp.liftAddHom g, ?_, (injective_iff_map_eq_zero _).mpr (fun u he =>
    by_contra fun hu => hi u hu 0 (he.trans (smul_zero m).symm)), hi⟩
  simp [eval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm]


theorem in_ideal {R : Type} [CommRing R] (I : Ideal R) (m : ℕ) (z : R)
    (h : (m : R ⧸ I) * Ideal.Quotient.mk I z = 0) : m • z ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_nsmul,nsmul_eq_mul,h]

variable (p e : ℕ) [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Kq" => ZMod (p ^ e)
local notation "Aq" => Series Kq
local notation "E2" => Chart (p := p) (e := e)
local notation "π2" => projectSeries (p := p) (e := e)
local notation "L2" => inclL (p := p) (e := e)
local notation "R2" => inclR (p := p) (e := e)
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
local notation "STq" => (Sq ⊗[Dq] Sq)
local notation "ordq" => (p ^ e : ℕ)

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000 in
/-- For every prime and positive exponent the chosen rank-six subgroup
supports a whole direct sum whose reduction in the ordinary tensor product
is still independent. The subgroup may depend on both parameters. -/
theorem family_at (he : 0 < e) {a b c d : Dq}
    (hgood : Good (fun i => rho p e (ge (hor i))) (fun i => rho p e (ge (ver i))) a b c d) :
    let Γ := gamma ordq a b c d
    ∃ (_ : Group.FG Γ), Dense (Γ : Set Gq) ∧
      Nonempty (Zsix ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ Kq) →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ ordq • w := by
  have hm : 1 < ordq := one_lt_pow₀ hp.out.one_lt he.ne'
  obtain ⟨I,P,hb,hs⟩ :=
    grid_survives (p := p) (e := e) int_hor int_ver jets_hor jets_ver
      (rho p e) (rho_hor p e) (rho_ver p e) hgood
  obtain ⟨pc,pd,pa,pb,_⟩ := hgood
  choose u hu using hs
  let z : ℕ × ℕ → STq := fun t => u t.1 t.2
  let x := P (lf (p := p) Sq (ge (hor 1)-1))
  let y := P (lf (p := p) Sq (ge (ver 1)-1))
  let Γ := gamma ordq a b c d
  refine ⟨gamma_fg ordq a b c d,gamma_dense ordq a b c d,
    gamma_rank ordq (pow_ne_zero e hp.out.ne_zero) pc pd pa pb,?_⟩
  obtain ⟨π,_,hπ,hker⟩ := TensorBalance.comparison Dq Γ
  have hz : (↑ordq : E2 ⧸ I) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (Ideal.Quotient.mk I) (char_m L2)
  have hp' {t : STq} (h : π t = 0) : P t = 0 := by
    apply vanish_bal ordq (T := E2 ⧸ I) (a := a) (b := b) (c := c) (d := d) P hb
    change t ∈ balancedRelations Dq Γ
    rw [← hker]
    exact h
  have h₀ (t) : ordq • π (z t) = 0 := by
    rw [← map_nsmul,← LinearMap.mem_ker,hker]
    rcases t with ⟨i,j⟩
    apply inside_le
    exact in_ideal (R := STq) (inside Γ) ordq (u i j) (((hu i j).2 _ (Ideal.Quotient.mk (inside Γ)) (inside_binds ordq a b c d)).1)
  obtain ⟨f,_,hf,hw⟩ := lift_independent (S := STq) (M := Sq ⊗[MonoidAlgebra Dq Γ] Sq) (E := E2 ⧸ I) ordq hm (show STq →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq) from π.toAddMonoidHom) hπ
    P.toAddMonoidHom hp' hz x y z h₀
    (fun i j => ((hu i j).2 (E2 ⧸ I) P hb).2.1)
    (fun i j => ((hu i j).2 (E2 ⧸ I) P hb).2.2)
    (fun i j t ht hlt => by rw [nsmul_eq_mul]; exact (hu i j).1 t ht hlt)
  exact ⟨f,hf,hw⟩

theorem uniform :
    ∃ a b c d : Dq, ∀ e' : ℕ, 0 < e' →
    let Γ := gamma (p ^ e') a b c d
    ∃ (_ : Group.FG Γ), Dense (Γ : Set Gq) ∧
      Nonempty (Zsix ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ ZMod (p ^ e')) →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ (p ^ e' : ℕ) • w := by
  have := many_pads (p := p)
  obtain ⟨a,b,c,d,h⟩ := simultaneous
    (fun i => Good (fun t => rho p i (ge (hor t))) (fun t => rho p i (ge (ver t))))
    (fun i => generic_good (reduce_axis int_hor (rho p i) (rho_hor p i))
      (reduce_axis int_ver (rho p i) (rho_ver p i)))
  exact ⟨a,b,c,d,fun i hi => family_at p i hi (h i)⟩

theorem family (he : 0 < e) :
    ∃ (Γ : Subgroup Gq) (_ : Group.FG Γ), Dense (Γ : Set Gq) ∧
      Nonempty (Zsix ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ Kq) →+ (Sq ⊗[MonoidAlgebra Dq Γ] Sq),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ ordq • w := by
  obtain ⟨a,b,c,d,h⟩ := uniform p
  exact ⟨gamma ordq a b c d,h e he⟩

end PrimeGrid
