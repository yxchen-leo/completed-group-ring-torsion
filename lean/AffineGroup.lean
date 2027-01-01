module

public import CyclotomicPeriod
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The finite p-group of affine permutations
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
variable {p b : ℕ} [hp : Fact p.Prime]

@[ext] structure PT (p b : ℕ) where
  i : Slot p b
  j : Time p b

namespace PT

def asProd (p b : ℕ) : PT p b ≃ Slot p b × Time p b :=
  ⟨fun x => (x.i,x.j),fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (PT p b) := Fintype.ofEquiv _ (asProd p b).symm

instance : One (PT p b) := ⟨⟨0,0⟩⟩
instance : Mul (PT p b) := ⟨fun a b => ⟨a.i + phase a.j * b.i, a.j + b.j⟩⟩
instance : Inv (PT p b) := ⟨fun a => ⟨-(phase (-a.j)*a.i), -a.j⟩⟩

omit hp in
theorem i_mul (x y : PT p b) : (x*y).i = x.i + phase x.j * y.i := rfl
omit hp in
theorem j_mul (x y : PT p b) : (x*y).j = x.j + y.j := rfl
omit hp in
theorem i_one : (1 : PT p b).i = 0 := rfl
omit hp in
theorem j_one : (1 : PT p b).j = 0 := rfl

instance : Group (PT p b) where
  mul_assoc a b z := PT.ext (by
    simp only [i_mul,j_mul,phase_add,mul_add,mul_assoc,add_assoc]) (add_assoc _ _ _)
  one_mul a := PT.ext (by rw [i_mul,i_one,j_one,phase_zero,one_mul,zero_add]) (zero_add _)
  mul_one a := PT.ext (by rw [i_mul,i_one,mul_zero,add_zero]) (add_zero _)
  inv_mul_cancel a := PT.ext (neg_add_cancel _) (neg_add_cancel _)

theorem cardinal : Nat.card (PT p b) = q p b * N p b :=
  (Nat.card_congr (asProd p b)).trans
    (Nat.card_eq_fintype_card.trans
      ((Fintype.card_prod _ _).trans (congrArg₂ (· * ·) (ZMod.card _) (ZMod.card _))))

theorem p_group : IsPGroup p (PT p b) :=
  IsPGroup.of_card (n := b+c p+b) (cardinal.trans (pow_add p _ _).symm)

def A (p b : ℕ) : PT p b := ⟨1,0⟩
def B (p b : ℕ) : PT p b := ⟨0,1⟩

omit hp in
theorem mul_zero_j (x : Slot p b) (y : PT p b) :
    (⟨x,0⟩ : PT p b) * y = ⟨x + y.i,y.j⟩ :=
  PT.ext ((congrArg (x + ·) ((congrArg (· * y.i) phase_zero).trans (one_mul _)))) (zero_add _)

omit hp in
theorem mul_zero_i (x : Time p b) (y : PT p b) :
    y * (⟨0,x⟩ : PT p b) = ⟨y.i,y.j + x⟩ :=
  PT.ext ((congrArg (y.i + ·) (mul_zero _)).trans (add_zero _)) rfl

theorem pow_A (n : ℕ) : (A p b)^n = ⟨n,0⟩ :=
  Nat.rec (motive := fun k => (A p b)^k = ⟨k,0⟩)
    ((pow_zero _).trans (PT.ext (Nat.cast_zero.symm) rfl))
    (fun k ih => (pow_succ _ k).trans ((congrArg (· * A p b) ih).trans
      ((mul_zero_j _ _).trans (PT.ext (Nat.cast_succ k).symm rfl)))) n

theorem pow_B (n : ℕ) : (B p b)^n = ⟨0,n⟩ :=
  Nat.rec (motive := fun k => (B p b)^k = ⟨0,k⟩)
    ((pow_zero _).trans (PT.ext rfl Nat.cast_zero.symm))
    (fun k ih => (pow_succ _ k).trans ((congrArg (· * B p b) ih).trans
      ((mul_zero_i _ _).trans (PT.ext rfl (Nat.cast_succ k).symm)))) n

theorem normal_form (m n : ℕ) : (A p b)^m * (B p b)^n = ⟨m,n⟩ :=
  (congrArg₂ (· * ·) (pow_A m) (pow_B n)).trans (mul_zero_i _ _ |>.trans (PT.ext rfl (zero_add _)))

theorem generate (g : PT p b) : (A p b)^g.i.val * (B p b)^g.j.val = g :=
  (normal_form _ _).trans (PT.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _))

theorem commute_generators : B p b * A p b = (A p b)^(r p) * B p b := by
  rw [pow_A,show B p b = ⟨0,1⟩ from rfl,mul_zero_i]
  exact PT.ext (by simp [i_mul,A]) (by simp [j_mul,A])

def aff (a : PT p b) (k : Slot p b) : Slot p b := a.i + phase a.j * k
def shift (a : PT p b) (k : Time p b) : Time p b := a.j + k

omit hp in
theorem aff_one (k : Slot p b) : aff (1 : PT p b) k = k := by
  rw [aff,i_one,j_one,phase_zero,one_mul,zero_add]

theorem aff_mul (x y : PT p b) (k : Slot p b) : aff (x*y) k = aff x (aff y k) := by
  simp only [aff,i_mul,j_mul,phase_add,add_assoc,mul_add,mul_assoc]

omit hp in
theorem shift_one (k : Time p b) : shift (1 : PT p b) k = k := zero_add _

omit hp in
theorem shift_mul (x y : PT p b) (k : Time p b) : shift (x*y) k = shift x (shift y k) :=
  add_assoc _ _ _

omit hp in
theorem aff_w (x : PT p b) (k : Slot p b) :
    aff x (k + w p b) = aff x k + w p b := by
  rw [aff,aff,mul_add,phase_w,add_assoc]

theorem aff_faithful {g h : PT p b} (h₀ : aff g 0 = aff h 0) (h₁ : aff g 1 = aff h 1) :
    g = h := by
  simp only [aff, mul_zero, mul_one, add_zero] at h₀ h₁
  exact PT.ext h₀ (phase_inj (add_left_cancel (h₁.trans (congrArg (· + phase h.j) h₀.symm))))

def permute {ι V : Type} [CommGroup V] (a : PT p b → ι → ι)
    (h1 : ∀ k, a 1 k = k) (hm : ∀ g h k, a (g*h) k = a g (a h k)) :
    PT p b →* MulAut (ι → V) where
  toFun g := {
    toFun := fun f k => f (a g⁻¹ k)
    invFun := fun f k => f (a g k)
    left_inv := fun f => funext fun k => congrArg f ((hm _ _ _).symm.trans
      ((congrArg (fun u => a u k) (inv_mul_cancel g)).trans (h1 k)))
    right_inv := fun f => funext fun k => congrArg f ((hm _ _ _).symm.trans
      ((congrArg (fun u => a u k) (mul_inv_cancel g)).trans (h1 k)))
    map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => funext fun k => congrArg f
    ((congrArg (fun u => a u k) inv_one).trans (h1 k))
  map_mul' g h := MulEquiv.ext fun f => funext fun k => congrArg f
    ((congrArg (fun u => a u k) (mul_inv_rev g h)).trans (hm _ _ _))

variable {V : Type} [CommGroup V]

def action : PT p b →* MulAut (Slot p b → V) := permute aff aff_one aff_mul

def rotate : PT p b →* MulAut (Time p b → V) := permute shift shift_one shift_mul

theorem act_single (g : PT p b) (i : Slot p b) (x : V) :
    action g (Pi.mulSingle i x : Slot p b → V) = Pi.mulSingle (aff g i) x := by
  funext k
  have he : aff g⁻¹ k = i ↔ k = aff g i := ⟨fun h => by
    simpa only [← aff_mul, mul_inv_cancel, aff_one] using congrArg (aff g) h,
    fun h => by simpa only [← aff_mul, inv_mul_cancel, aff_one] using congrArg (aff g⁻¹) h⟩
  change (Pi.mulSingle i x : Slot p b → V) (aff g⁻¹ k) = _
  simp only [Pi.mulSingle_apply,he]

end PT

end

end TwoGenerators
