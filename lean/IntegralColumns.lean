module

public import AffineGroup

/-!
# Integral cyclotomic columns and the six separating operators
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT
variable {p b : ℕ} [hp : Fact p.Prime] {V : Type} [CommGroup V]

def spike (k : Slot p b) : V →* (Slot p b → V) where
  toFun := fun x => Pi.mulSingle k x
  map_one' := Pi.mulSingle_one k
  map_mul' := Pi.mulSingle_mul (f := fun _ => V) k

def col (k : Slot p b) : V →* (Slot p b → V) :=
  spike k / spike (p:=p) (b:=b) (k + w p b)

omit hp in
theorem col_apply (k j : Slot p b) (x : V) :
    col k x j = (if j = k then x else 1) / (if j = k + w p b then x else 1) :=
  congrArg₂ (· / ·) (Pi.mulSingle_apply k x j) (Pi.mulSingle_apply (k + w p b) x j)

theorem at_zero (x : V) : col (0 : Slot p b) x 0 = x := by
  simp [col_apply, Ne.symm (w_ne p b)]

theorem act_col (g : PT p b) (i : Slot p b) (x : V) :
    action g (col i x) = col (g.aff i) x := by
  change action g (Pi.mulSingle i x / Pi.mulSingle (i + w p b) x : Slot p b → V) = _
  rw [map_div,act_single,act_single,aff_w]
  rfl

theorem shift_col (n : ℕ) (i : Slot p b) (x : V) :
    action (A p b ^ n) (col i x) = col ((n : Slot p b) + i) x := by
  simp only [act_col,pow_A,aff,phase_zero,one_mul]

omit hp in
theorem col_tel (i : Slot p b) (x : V) (n : ℕ) :
    ∏ j ∈ Finset.range n, col (i + (w p b : Slot p b) * (j : Slot p b)) x =
      spike i x / spike (i + (w p b : Slot p b) * (n : Slot p b)) x := by
  have h := Finset.prod_range_div' (fun j => spike (i + (w p b : Slot p b) * (j : Slot p b)) x) n
  simpa only [col,MonoidHom.div_apply,Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,mul_add,
    mul_one,← add_assoc] using h

omit hp in
theorem col_rel (i : Slot p b) (x : V) :
    ∏ j ∈ Finset.range p, col (i + (w p b : Slot p b) * (j : Slot p b)) x = 1 := by
  rw [col_tel, w_killed, add_zero, div_self']

def sample (i : Slot p b) (j : Time p b) : PT p b := ⟨-(phase j * i),j⟩

def inspectCol (i : Slot p b) : (Slot p b → V) →* (Slot p b → V) where
  toFun y := ∏ j, action (sample i j) y
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,Finset.prod_mul_distrib]

theorem sample_col (i t : Slot p b) (j : Time p b) (x : V) :
    action (sample i j) (col t x) = col (phase j * (t - i)) x := by
  simp only [act_col,aff,sample,mul_add,mul_neg,sub_eq_add_neg,add_comm]

theorem on_target (i : Slot p b) (x : V) :
    inspectCol i (col i x) = col (0 : Slot p b) (x ^ N p b) := by
  simp [inspectCol,sample_col,ZMod.card]

theorem off_target (y : Slot p b) (hy : (p : Slot p b)^c p * y ≠ 0) (x : V) :
    ∏ j : Time p b, col (phase j * y) x = 1 := by
  obtain ⟨a,ha⟩ := step_off y hy
  have hc : (∏ j : Time p b, spike (phase j * y + (w p b : Slot p b)) x) =
      ∏ j : Time p b, spike (phase j * y) x :=
    Fintype.prod_equiv (Equiv.addRight a) _ _ fun j => by
      change _ = spike (phase (j+a) * y) x
      simp only [phase_add,mul_assoc,ha,mul_add,phase_w]
  simp only [col,MonoidHom.div_apply,Finset.prod_div_distrib,hc,div_self']

theorem cross_term (hN : 6 ≤ N p b) {i t : Fin 6} (h : t ≠ i) (x : V) :
    inspectCol (i.val : Slot p b) (col (t.val : Slot p b) x) = 1 := by
  simpa only [inspectCol,MonoidHom.coe_mk,OneHom.coe_mk,sample_col] using
    off_target _ (distinct_small hN t i h) x

def pack (p b : ℕ) (g : Fin 6 → V) : Slot p b → V :=
  ∏ i, col (i.val : Slot p b) (g i)

theorem separate (hN : 6 ≤ N p b) (g : Fin 6 → V) (i : Fin 6) :
    inspectCol (i.val : Slot p b) (pack p b g) = col (0 : Slot p b) ((g i)^N p b) := by
  rw [pack, map_prod, Fintype.prod_eq_single i (fun t h => cross_term hN h (g t)),on_target]

theorem recover (hN : 6 ≤ N p b) (g : Fin 6 → V) (i : Fin 6) (k : ℕ) :
    action (A p b ^ k) (inspectCol (i.val : Slot p b) (pack p b g)) =
      col (k : Slot p b) ((g i)^N p b) := by
  rw [separate hN,shift_col,add_zero]

theorem from_basis (x : V) (H : Subgroup (Slot p b → V))
    (h : ∀ i : Fin (d p b), col (i.val : Slot p b) x ∈ H) (k : Slot p b) :
    col k x ∈ H := by
  by_cases hk : k.val < d p b
  · exact (ZMod.natCast_zmod_val k) ▸ h ⟨k.val,hk⟩
  have h₀ : k.val - d p b < w p b := by
    have := k.val_lt
    have := w_lt p b
    unfold d at hk ⊢
    omega
  let i := k.val - d p b
  have hlt (j) (hj : j ∈ Finset.range (p-1)) : i + w p b * j < d p b :=
    (Nat.add_lt_add_right h₀ (w p b * j)).trans_le (by
      rw [d_eq,add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Finset.mem_range.mp hj))
  have hlast : (i : Slot p b) + (w p b : Slot p b) * ↑(p-1 : ℕ) = k := by
    rw [← Nat.cast_mul,← d_eq,← Nat.cast_add,Nat.sub_add_cancel (le_of_not_gt hk),
      ZMod.natCast_zmod_val]
  have hprod := col_rel (i : Slot p b) x
  rw [← Nat.sub_add_cancel hp.out.pos,Finset.prod_range_succ,Nat.sub_add_cancel hp.out.pos,hlast] at hprod
  exact (H.mul_mem_cancel_left (H.prod_mem (t := Finset.range (p-1))
    (f := fun j => col ((i : Slot p b) + (w p b : Slot p b) * (j : Slot p b)) x)
    fun j hj => by simpa only [Nat.cast_add,Nat.cast_mul] using h ⟨_,hlt j hj⟩)).mp
    (hprod.symm ▸ H.one_mem)

def columns (p b : ℕ) : (Fin (d p b) → V) →* (Slot p b → V) :=
  MonoidHom.mk' (fun f => ∏ i, col (i.val : Slot p b) (f i))
    (fun _ _ => by simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib])

omit hp in
theorem val_col (i : Fin (d p b)) :
    ((i.val : Slot p b) + w p b).val = i.val + w p b := by
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (Nat.add_lt_of_lt_sub i.isLt)]

omit hp in
theorem val_basis (i : Fin (d p b)) :
    (i.val : Slot p b).val = i.val :=
  ZMod.val_natCast_of_lt (i.isLt.trans_le (Nat.sub_le ..))

theorem leading (i : Fin (d p b)) (x : V) : col (i.val : Slot p b) x i.val = x := by
  simp [col_apply, w_ne p b]

omit hp in
theorem below {i j : Fin (d p b)} (h : i < j) (x : V) :
    col (j.val : Slot p b) x i.val = 1 := by
  have h₁ : (i.val : Slot p b) ≠ (j.val : Slot p b) := fun e =>
    h.ne (Fin.ext ((val_basis i).symm.trans ((congrArg ZMod.val e).trans (val_basis j))))
  have h₂ : (i.val : Slot p b) ≠ (j.val : Slot p b) + w p b := fun e =>
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.le_add_right _ _)))
      ((val_basis i).symm.trans ((congrArg ZMod.val e).trans (val_col j)))
  rw [col_apply,ite_eq_right h₁,ite_eq_right h₂,div_self']

theorem independent_col (f : Fin (d p b) → V) (h : columns p b f = 1) (i : Fin (d p b)) :
    f i = 1 := by
  refine wellFounded_lt.induction (C := fun j => f j = 1) i (fun j ih => ?_)
  have h0 (k : Fin (d p b)) (hk : k ≠ j) : col (k.val : Slot p b) (f k) j.val = 1 :=
    (lt_or_gt_of_ne hk).elim (fun e => by rw [ih k e,map_one,Pi.one_apply])
      (fun e => below e _)
  have hj : (∏ k, col (k.val : Slot p b) (f k)) (j.val : Slot p b) = 1 :=
    congrFun h (j.val : Slot p b)
  simpa only [Finset.prod_apply,Fintype.prod_eq_single j h0,leading] using hj

theorem columns_inj : Function.Injective (columns p b (V := V)) :=
  (MonoidHom.ker_eq_bot_iff _).mp ((Subgroup.eq_bot_iff_forall _).mpr
    (fun f hf => funext (independent_col f (MonoidHom.mem_ker.mp hf))))

omit hp in
theorem columns_single (i : Fin (d p b)) (x : V) :
    columns p b (Pi.mulSingle i x) = col (i.val : Slot p b) x := by
  simpa only [columns,MonoidHom.mk'_apply,Pi.mulSingle_eq_same] using
    (Fintype.prod_eq_single (f := fun j : Fin (d p b) =>
      col (j.val : Slot p b) ((Pi.mulSingle i x : Fin (d p b) → V) j)) i
      (by intro j hj; rw [Pi.mulSingle_eq_of_ne hj,map_one]))

theorem col_in_range (i : Slot p b) (x : V) :
    col i x ∈ (columns p b).range :=
  from_basis x (columns p b).range (fun j => ⟨Pi.mulSingle j x,columns_single j x⟩) i

end

end TwoGenerators
