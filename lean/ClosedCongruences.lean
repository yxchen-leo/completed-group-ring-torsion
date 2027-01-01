module

public import AffineTopology
public import Iwasawa

/-!
# The closed congruences exclude torsion in the lifts
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct AllOrders Filter Topology
variable {p b : ℕ} [hp : Fact p.Prime]

abbrev Line (p : ℕ) [Fact p.Prime] := Multiplicative ℤ_[p]
abbrev Space (p b : ℕ) [Fact p.Prime] := S p b (Plane p) (Line p)

theorem unit_r (p : ℕ) [h : Fact p.Prime] : IsUnit (r p : ℤ_[p]) := by
  by_contra hn
  have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
  have h₁ := dvd_sub hd (dvd_pow_self (p : ℤ_[p]) (c_pos p).ne')
  exact (PadicInt.irreducible_p (p:=p)).not_isUnit
    (isUnit_of_dvd_one (by simpa only [r,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
      add_sub_cancel_right] using h₁))

def zed (p b : ℕ) [Fact p.Prime] (k : Time p b) : Line p :=
  Multiplicative.ofAdd ((↑((unit_r p).unit⁻¹) : ℤ_[p])^k.val)

def tick (p : ℕ) [Fact p.Prime] : Line p := Multiplicative.ofAdd 1

def digit (n : ℕ) (x : Line p) : ZMod (p^n) := PadicInt.toZModPow n x.toAdd

theorem digit_mul (n : ℕ) (x y : Line p) :
    digit n (x*y) = digit n x + digit n y :=
  map_add _ x.toAdd y.toAdd

theorem digit_inv (n : ℕ) (x : Line p) : digit n x⁻¹ = -digit n x :=
  map_neg _ x.toAdd

theorem digit_one (n : ℕ) : digit n (1 : Line p) = 0 := map_zero _

theorem zed_scale (k : Time p b) : (zed p b k).toAdd * (r p : ℤ_[p])^k.val = 1 := by
  change (↑((unit_r p).unit⁻¹) : ℤ_[p])^k.val * (r p : ℤ_[p])^k.val = 1
  rw [← mul_pow,show ↑((unit_r p).unit⁻¹) * (r p : ℤ_[p]) = 1 from (unit_r p).unit.inv_mul,one_pow]

theorem zed_digit (k : Time p b) :
    digit (b+c p) (zed p b k) = phase (-k) := by
  refine left_inv_eq_right_inv ?_ (phase_inv k)
  simpa only [map_mul,map_pow,map_natCast,map_one,digit,phase] using
    congrArg (PadicInt.toZModPow (b+c p)) (zed_scale k)

def Good (a : Space p b) : Prop :=
  (∀ k : Time p b, digit (b+c p) (a.left.2.1 k) = a.right.i * phase (-k)) ∧
  digit b a.left.2.2 = a.right.j

theorem good_one : Good (1 : Space p b) :=
  ⟨fun _ => (digit_one _).trans (zero_mul _).symm,digit_one _⟩

theorem shift_phase (a k : Time p b) :
    phase (-(-a+k)) = phase a * phase (-k) := by
  rw [neg_add,neg_neg,phase_add]

theorem good_mul {x y : Space p b} (hx : Good x) (hy : Good y) : Good (x*y) := by
  refine ⟨fun k => ?_,(digit_mul _ _ _).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  change digit (b+c p) (x.left.2.1 k * y.left.2.1 (-x.right.j + k)) =
    (x.right.i + phase x.right.j * y.right.i) * phase (-k)
  rw [digit_mul,hx.1,hy.1,shift_phase,add_mul,← mul_assoc,mul_comm y.right.i]

theorem good_inv {x : Space p b} (hx : Good x) : Good x⁻¹ := by
  refine ⟨fun k => ?_,(digit_inv _ _).trans (congrArg Neg.neg hx.2)⟩
  change digit (b+c p) (x.left.2.1 (-(-x.right.j) + k))⁻¹ =
    -(phase (-x.right.j)*x.right.i) * phase (-k)
  rw [digit_inv,hx.1,shift_phase,neg_mul,← mul_assoc,mul_comm x.right.i]

theorem good_X : Good (X (Plane p) (zed p b)) :=
  ⟨fun k => (zed_digit k).trans (one_mul _).symm,digit_one _⟩

theorem good_Y (g : Fin 6 → Plane p) : Good (Y p b g (tick p)) :=
  ⟨fun _ => (digit_one _).trans (zero_mul _).symm,map_one (PadicInt.toZModPow _)⟩

def admissible (p b : ℕ) [Fact p.Prime] : Subgroup (Space p b) where
  carrier := {x | Good x}
  one_mem' := good_one
  mul_mem' := good_mul
  inv_mem' := good_inv

theorem fixed_digit {Z : Type} [TopologicalSpace Z] (f : Z → Line p) (hf : Continuous f)
    (a : Z) (n : ℕ) : ∀ᶠ y in 𝓝 a, digit n (f y) = digit n (f a) :=
  PlaneAlgebra.near_residue (fun y => (f y).toAdd) hf a n

theorem admissible_closed : IsClosed (admissible p b : Set (Space p b)) := by
  refine isClosed_of_closure_subset (fun x hx => ?_)
  have h : ∃ᶠ y in 𝓝 x, Good y ∧ y.right = x.right :=
    (mem_closure_iff_frequently.mp hx).and_eventually
      (cont_right.continuousAt.preimage_mem_nhds ((isOpen_discrete {x.right}).mem_nhds rfl))
  exact (show Good x from
    ⟨fun k =>
      let ⟨y,⟨hy,he⟩,h₁⟩ := (h.and_eventually (fixed_digit (fun z => z.left.2.1 k)
        ((continuous_apply k).comp cont_left.snd.fst) x (b+c p))).exists
      h₁.symm.trans ((hy.1 k).trans (congrArg (fun u : PT p b => u.i * phase (-k)) he)),
    let ⟨y,⟨hy,he⟩,h₂⟩ := (h.and_eventually (fixed_digit (fun z => z.left.2.2)
      cont_left.snd.snd x b)).exists
    h₂.symm.trans (hy.2.trans (congrArg PT.j he))⟩)

abbrev envelope (p b : ℕ) [Fact p.Prime] (g : Fin 6 → Plane p) :=
  ambient (zed p b) g (tick p)

theorem congruences (g : Fin 6 → Plane p) : envelope p b g ≤ admissible p b :=
  (generated (zed p b) g (tick p)).topologicalClosure_minimal
    ((Subgroup.closure_le _).mpr (Set.insert_subset good_X
      (Set.singleton_subset_iff.mpr (good_Y g)))) admissible_closed

theorem last_pow (x : Space p b) (n : ℕ) : (x^n).left.2.2 = x.left.2.2 ^ n :=
  Nat.rec (motive := fun i => (x^i).left.2.2 = x.left.2.2 ^ i)
    (by rw [pow_zero,pow_zero]; rfl)
    (fun i ih => by rw [pow_succ',pow_succ' x.left.2.2]; exact congrArg (x.left.2.2 * ·) ih) n

theorem middle_pow (x : Space p b) (h : x.right.j = 0) (n : ℕ) :
    (x^n).left.2.1 = x.left.2.1^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    have hr : rotate x.right (x^n).left.2.1 = (x^n).left.2.1 :=
      funext fun k => congrArg (x^n).left.2.1 (show -x.right.j + k = k from
        by rw [h,neg_zero,zero_add])
    rw [pow_succ',pow_succ' x.left.2.1]
    exact congrArg (x.left.2.1 * ·) (hr.trans ih)

theorem no_period (x : Space p b) (hx : Good x) {n : ℕ} (hn : n ≠ 0)
    (he : x^n = 1) : x = 1 := by
  have ht : x.left.2.2 = 1 := (pow_eq_one_iff_left hn).mp
    ((last_pow x n).symm.trans (congrArg (fun y : Space p b => y.left.2.2) he))
  have hj : x.right.j = 0 := hx.2.symm.trans ((congrArg (digit b) ht).trans (digit_one b))
  have hw : x.left.2.1 = 1 := (pow_eq_one_iff_left hn).mp
    ((middle_pow x hj n).symm.trans (congrArg (fun y : Space p b => y.left.2.1) he))
  have hi := hx.1 0
  simp only [hw,Pi.one_apply,digit_one,neg_zero,phase_zero,mul_one] at hi
  have hl : (inl x.left : Space p b) = x :=
    SemidirectProduct.ext rfl (PT.ext hi hj.symm)
  have he' : x.left^n = 1 := inl_injective (φ:=move (p:=p) (b:=b))
    (by rw [map_pow,hl,he,map_one])
  exact hl.symm.trans ((congrArg inl ((pow_eq_one_iff_left hn).mp he')).trans (map_one inl))

theorem torsion_free (g : Fin 6 → Plane p) : IsMulTorsionFree (envelope p b g) :=
  (isMulTorsionFree_iff _).mpr fun n hn x y h he =>
    div_eq_one.mp (Subtype.ext (no_period (x/y).val
      (congruences g (x/y).property) hn
      (congrArg (fun z : ↥(envelope p b g) => z.val)
        ((h.div_pow n).trans (div_eq_one.mpr he)))))

end

end TwoGenerators
