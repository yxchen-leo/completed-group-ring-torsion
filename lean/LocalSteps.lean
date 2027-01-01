module

public import PlaneSupport
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
Finite descent for nested fields, lifting local cycles and regular pairs.
The geometry providing the diagrams is kept separate from these deductions.
-/

@[expose] public section

namespace LocalSteps

/-- A finite system of linear equations acquiring nontrivial solutions
over every field in a descending chain already has a nontrivial solution
over their intersection. This proves the descent step for the fixed forms
without a choice of differentials or a separability assumption. -/
theorem descend {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (L : (ι → K) →ₗ[K] V) (k : ℕ → Subfield K) (hk : Antitone k)
    (h : ∀ x, L x = 0 → (∀ i n, x i ∈ k n) → x = 0) :
    ∃ n : ℕ, ∀ x, L x = 0 → (∀ i, x i ∈ k n) → x = 0 := by
  classical
  let Rel (s : Finset ι) (n : ℕ) (x : ι → K) :=
    L x = 0 ∧ (∀ i, x i ∈ k n) ∧ (∀ i, i ∉ s → x i = 0)
  have aux (s : Finset ι) : ∃ n : ℕ, ∀ x, Rel s n x → x = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_contra! he
      have ht (i : s) := ih _ (Finset.erase_ssubset i.2)
      choose b hb using ht
      let m := Finset.univ.sup b
      have uniq (i : s) (x) (hx : Rel s m x) (hz : x i.val = 0) : x = 0 := by
        apply hb i
        refine ⟨hx.1,fun j => hk (Finset.le_sup (Finset.mem_univ i)) (hx.2.1 j),?_⟩
        intro j hj
        by_cases e : j = i.val
        · exact e.symm ▸ hz
        · exact hx.2.2 j (fun hu => hj (Finset.mem_erase.mpr ⟨e,hu⟩))
      obtain ⟨x,hx,hne⟩ := he m
      obtain ⟨i,hi⟩ : ∃ i : ι, x i ≠ 0 := by
        by_contra! he'
        exact hne (funext he')
      let a : s := ⟨i, by by_contra hh; exact hi (hx.2.2 i hh)⟩
      have hh : (x i)⁻¹ • x = 0 := by
        refine h _ (by rw [map_smul,hx.1,smul_zero]) ?_
        intro j n
        obtain ⟨y,hy,hn⟩ := he (max m n)
        have hy' (j) : y j ∈ k m := hk (le_max_left _ _) (hy.2.1 j)
        have hyi : y i ≠ 0 := fun h0 => hn (uniq a _ ⟨hy.1,hy',hy.2.2⟩ h0)
        have eq : y i • x - x i • y = 0 := by
          apply uniq a
          · refine ⟨by rw [map_sub,map_smul,map_smul,hx.1,hy.1,smul_zero,smul_zero,sub_zero],?_,?_⟩
            · exact fun u => (k m).sub_mem ((k m).mul_mem (hy' i) (hx.2.1 u))
                ((k m).mul_mem (hx.2.1 i) (hy' u))
            · intro u hu
              rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,hx.2.2 u hu,hy.2.2 u hu,
                smul_zero,smul_zero,sub_zero]
          · change y i * x i - x i * y i = 0
            rw [mul_comm,sub_self]
        have e := congrFun (sub_eq_zero.mp eq) j
        rw [Pi.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv,
          (div_eq_div_iff hi hyi).mpr (by rw [mul_comm,mul_comm (y j)]; exact e)]
        exact hk (le_max_right _ _) ((k _).div_mem (hy.2.1 j) (hy.2.1 i))
      exact hi (by simpa [hi] using congrFun hh i)
  obtain ⟨n,hn⟩ := aux Finset.univ
  exact ⟨n,fun x hx hv => hn x ⟨hx,hv,by simp⟩⟩

section Patching
variable {A B X Y G Z M N : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G] [AddCommGroup Z]
  [AddCommGroup M] [AddCommGroup N]

/-- A diagram chase for enlarging support. The boundary correction lives
in a single line contribution, represented here by b. -/
theorem patch (m : ℕ) (res : X →+ Y) (i : A →+ B)
    (δ : X →+ A) (δ' : Y →+ B) (j : A →+ M) (j' : B →+ M)
    (g : G →+ X) (g' : G →+ Y) (red : Y →+ Z)
    (nat₁ : ∀ x, δ' (res x) = i (δ x)) (nat₂ : ∀ a, j' (i a) = j a)
    (nat₃ : ∀ v, res (g v) = g' v)
    (ex₁ : ∀ a, j a = 0 → ∃ x, δ x = a)
    (ex₂ : ∀ y, δ' y = 0 → ∃ v, g' v = y)
    (cx : ∀ y, j' (δ' y) = 0) (zero : ∀ z : Z, m • z = 0)
    (y : Y) (a : A) (b : B) (hab : δ' y = i a + m • b)
    (hb : ∃ y', δ' y' = b) :
    ∃ x, red (res x) = red y := by
  obtain ⟨y',rfl⟩ := hb
  have h : δ' (y - m • y') = i a := by rw [map_sub,map_nsmul,hab,add_sub_cancel_right]
  obtain ⟨x,hx⟩ := ex₁ a (by rw [← nat₂,← h,cx])
  obtain ⟨v,hv⟩ := ex₂ (y - m • y' - res x) (by rw [map_sub,h,nat₁,hx,sub_self])
  exact ⟨g v + x,by rw [map_add,nat₃,hv,sub_add_cancel,map_sub,map_nsmul,zero,sub_zero]⟩

/-- Dividing an integral boundary after localization at one coordinate
produces an integral cycle. Only injectivity of that coordinate in
degree zero and modulo m in degree one is needed. -/
theorem divide_cycle (m : ℕ) (d : M →+ N) (x : M →+ M) (y : N →+ N)
    (comm : ∀ u, d (x u) = y (d u)) (reg : Function.Injective y)
    (modreg : ∀ u v, x u = m • v → ∃ w, u = m • w)
    (z u v : M) (hc : d (x u) = 0) (he : x z - x u = m • v) :
    ∃ w t, d w = 0 ∧ z = w + m • t := by
  obtain ⟨t,ht⟩ := modreg (z-u) v (by rw [map_sub,he])
  exact ⟨u,t,reg (by rw [← comm,hc,map_zero]),by rw [← ht,add_sub_cancel]⟩
end Patching

section Koszul
variable {R : Type} [CommRing R]

/-- Exactness in degrees one and two of the Koszul complex of a regular pair. -/
theorem regular_pair (x y : R) (hx : Function.Injective (fun a => x*a))
    (hy : ∀ b, x ∣ y*b → x ∣ b) :
    (∀ a b, x*a + y*b = 0 → ∃ z, a = -(y*z) ∧ b = x*z) ∧
      ∀ z, -(y*z) = 0 → x*z = 0 → z = 0 := by
  refine ⟨?_,fun z _ he => hx (he.trans (mul_zero x).symm)⟩
  intro a b h
  obtain ⟨z,rfl⟩ := hy b ⟨-a, by rw [mul_neg,eq_neg_iff_add_eq_zero,add_comm,h]⟩
  refine ⟨z,hx ?_,rfl⟩
  change x*a = x * -(y*z)
  rw [mul_neg,eq_neg_iff_add_eq_zero,mul_left_comm x y,h]

theorem clear (R : Type) [CommRing R] (x : R) (a b : R)
    (h : algebraMap R (Localization.Away x) a =
      algebraMap R (Localization.Away x) b) :
    ∃ n : ℕ, x^n * a = x^n * b := by
  obtain ⟨⟨_,n,rfl⟩,he⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x)
    (Localization.Away x)).mp h
  exact ⟨n,he⟩

end Koszul
end LocalSteps
