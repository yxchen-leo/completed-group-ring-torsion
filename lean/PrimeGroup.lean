module

public import PrimeChart

/-!
Rank, density, and the six equations for the balanced tensor product.
-/

@[expose] public section

namespace PrimeGrid
open OMA.S_mo_300445 TensorProduct
open PadicBalance (Usual)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Dq" => PadicInt p
local notation "Gq" => Multiplicative (Dq × Dq)
local notation "Sq" => (Completed Dq Gq : Type)
local notation "ONq" => OpenNormalSubgroup Gq
open Multiplicative
variable (m : ℕ)
noncomputable def six (a b c d : Dq) : Set Gq :=
  {hor 1,ver 1,hor (a*(m : Dq)),hor (c*(m : Dq)),hor a * ver (-b),hor c * ver (-d)}

noncomputable def gamma (a b c d : Dq) : Subgroup Gq :=
  Subgroup.closure (six m a b c d)

theorem gamma_fg (a b c d : Dq) : Group.FG (gamma m a b c d) := by
  apply (Group.fg_iff_subgroup_fg _).mpr
  exact (Subgroup.fg_iff _).mpr ⟨six m a b c d,rfl,by unfold six; simp⟩

theorem gamma_dense (a b c d : Dq) : Dense (gamma m a b c d : Set Gq) := by
  have hd : DenseRange (fun n : ℕ => (n:Dq)) := PadicInt.denseRange_natCast
  have h : DenseRange (fun t : ℕ × ℕ => Multiplicative.ofAdd ((t.1:Dq),(t.2:Dq))) :=
    hd.prodMap hd
  refine Dense.mono ?_ h
  rintro _ ⟨⟨i,n⟩,rfl⟩
  have hx : hor 1 ∈ gamma m a b c d := Subgroup.subset_closure (by simp [six])
  have hy : ver 1 ∈ gamma m a b c d := Subgroup.subset_closure (by simp [six])
  have hxy := (gamma m a b c d).mul_mem ((gamma m a b c d).pow_mem hx i)
    ((gamma m a b c d).pow_mem hy n)
  rw [← hor_nat,← ver_nat] at hxy
  have e : hor (p := p) i * ver n = Multiplicative.ofAdd ((i:Dq),(n:Dq)) := by
    rw [hor,ver,← ofAdd_add]
    simp
  rw [e] at hxy
  exact hxy


abbrev Zsix := Multiplicative (Fin 6 → ℤ)

/-- The six integer exponents in the order of the generators defining gamma. -/
noncomputable def word (a b c d : Dq) : Zsix →* Gq where
  toFun v :=
    hor 1 ^ v.toAdd 0 * ver 1 ^ v.toAdd 1 *
    hor (a*(m : Dq)) ^ v.toAdd 2 * hor (c*(m : Dq)) ^ v.toAdd 3 *
    (hor a * ver (-b)) ^ v.toAdd 4 * (hor c * ver (-d)) ^ v.toAdd 5
  map_one' := by simp
  map_mul' v w := by
    simp [zpow_add]
    ac_rfl

theorem word_injective (hm : m ≠ 0) {a b c d : Dq} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Function.Injective (word m a b c d) := by
  rw [injective_iff_map_eq_one]
  intro v hv
  have h := congrArg (fun g : Gq => g.toAdd) hv
  simp [word, hor, ver, zsmul_eq_mul] at h
  have hy := no_relation hd hb (i := v.toAdd 1) (j := -v.toAdd 5) (k := -v.toAdd 4)
    (by simpa only [Int.cast_neg, neg_mul, add_right_comm] using h.2)
  simp only [neg_eq_zero] at hy
  have hx := no_relation hc ha (i := v.toAdd 0)
    (j := v.toAdd 3 * ↑m) (k := v.toAdd 2 * ↑m)
    (by simpa [hy.2.1, hy.2.2, mul_assoc, mul_comm, mul_left_comm, add_right_comm] using h.1)
  simp only [mul_eq_zero, Int.natCast_eq_zero, hm, or_false] at hx
  apply Multiplicative.toAdd.injective
  funext i
  change v.toAdd i = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem word_range (a b c d : Dq) : (word m a b c d).range = gamma m a b c d := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp only [word, MonoidHom.coe_mk, OneHom.coe_mk]
    repeat' apply Subgroup.mul_mem
    all_goals apply Subgroup.zpow_mem
    all_goals apply Subgroup.subset_closure
    all_goals simp [six]
  · apply (Subgroup.closure_le _).mpr
    simp only [six, Set.insert_subset_iff, Set.singleton_subset_iff]
    let e := fun i : Fin 6 => Multiplicative.ofAdd (fun j : Fin 6 => if j = i then (1 : ℤ) else 0)
    refine ⟨⟨e 0, ?_⟩, ⟨e 1, ?_⟩, ⟨e 2, ?_⟩, ⟨e 3, ?_⟩, ⟨e 4, ?_⟩, ⟨e 5, ?_⟩⟩
    all_goals simp [word, e]

/-- The chosen dense subgroup is abstractly free abelian of rank six. -/
theorem gamma_rank (hm : m ≠ 0) {a b c d : Dq} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Nonempty (Zsix ≃* gamma m a b c d) :=
  ⟨(MonoidHom.ofInjective (word_injective m hm hc hd ha hb)).trans
    (MulEquiv.subgroupCongr (word_range m a b c d))⟩


local notation "STq" => (Sq ⊗[Dq] Sq)

noncomputable def bal (H : Subgroup Gq) : Submodule Dq STq := balancedRelations Dq H

noncomputable def inside (H : Subgroup Gq) : Ideal STq where
  carrier := {z | ∀ w : STq, z*w ∈ bal H}
  zero_mem' := fun w => by rw [zero_mul]; exact (bal H).zero_mem
  add_mem' := fun h₁ h₂ w => by rw [add_mul]; exact (bal H).add_mem (h₁ w) (h₂ w)
  smul_mem' r z hz w := by
    rw [smul_eq_mul,mul_comm r,mul_assoc]
    exact hz (r*w)

theorem inside_le {H : Subgroup Gq} {z : STq} (h : z ∈ inside H) : z ∈ bal H := by
  have he : z*1 ∈ bal H := h 1
  rwa [mul_one] at he

theorem balanced_mul {S : Type} [CommRing S] [Algebra (PadicInt p) S] (a b t : S) :
    (lf (p := p) S t - rt (p := p) S t) * (a ⊗ₜ[Dq] b) =
      (a*t) ⊗ₜ[Dq] b - a ⊗ₜ[Dq] (t*b) := by
  change (t ⊗ₜ[Dq] (1:S) - (1:S) ⊗ₜ[Dq] t) * _ = _
  rw [sub_mul,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,one_mul,mul_comm t a]

set_option synthInstance.maxSize 512 in
theorem inside_delta {H : Subgroup Gq} {x : Gq} (hx : x ∈ H) :
    lf (p := p) Sq (ge x)-rt (p := p) Sq (ge x) ∈ inside H := by
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    rw [balanced_mul a b (ge x)]
    exact Submodule.subset_span ⟨a,b,⟨x,hx⟩,rfl⟩
  | add w z hw hz => rw [mul_add]; exact (bal H).add_mem hw hz

set_option maxHeartbeats 750000 in
theorem inside_binds (a b c d : Dq) :
    let P := Ideal.Quotient.mk (inside (gamma m a b c d))
    Binds m (P.comp (lf (p := p) Sq)) (P.comp (rt (p := p) Sq)) (fun t => ge (hor t)) (fun t => ge (ver t))
      a b c d := by
  intro P
  have h (x : Gq) (hx : x ∈ six m a b c d) :
      P.comp (lf (p := p) Sq) (ge x) = P.comp (rt (p := p) Sq) (ge x) :=
    Ideal.Quotient.eq.mpr (inside_delta (Subgroup.subset_closure hx))
  refine ⟨h (hor 1) (by simp [six]),h (ver 1) (by simp [six]),h (hor (a*(m:Dq))) (by simp [six]),h (hor (c*(m:Dq))) (by simp [six]),?_,?_⟩
  · rw [← map_mul]
    exact h _ (by simp [six])
  · rw [← map_mul]
    exact h _ (by simp [six])

variable {T : Type} [CommRing T]

theorem same_inv {L R : Sq →+* T} {x : Gq} (h : L (ge x) = R (ge x)) :
    L (ge (x⁻¹)) = R (ge (x⁻¹)) := by
  have hl : L (ge (x⁻¹)) * L (ge x) = 1 := by rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  have hr : R (ge x) * R (ge (x⁻¹)) = 1 := by rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  calc
    _ = L (ge (x⁻¹)) * (R (ge x)*R (ge (x⁻¹))) := by rw [hr,mul_one]
    _ = _ := by rw [← h,← mul_assoc,hl,one_mul]

theorem same_gamma {L R : Sq →+* T} {a b c d : Dq}
    (h : Binds m L R (fun t => ge (hor t)) (fun t => ge (ver t)) a b c d)
    (x : Gq) (hx : x ∈ gamma m a b c d) : L (ge x) = R (ge x) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    simp only [six,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · rw [map_mul]; exact h₅
    · rw [map_mul]; exact h₆
  | one => rw [map_one,map_one,map_one]
  | mul x y _ _ h₁ h₂ => rw [map_mul,map_mul,map_mul,h₁,h₂]
  | inv _ _ ih => exact same_inv ih

theorem tensor_factors (a b : Sq) : a ⊗ₜ[Dq] b = lf (p := p) Sq a * rt (p := p) Sq b := by
  change _ = (a ⊗ₜ[Dq] (1:Sq)) * ((1:Sq) ⊗ₜ[Dq] b)
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem vanish_bal {a b c d : Dq} (P : STq →+* T)
    (h : Binds m (P.comp (lf (p := p) Sq)) (P.comp (rt (p := p) Sq)) (fun t => ge (hor t)) (fun t => ge (ver t))
      a b c d) {z : STq} (hz : z ∈ bal (gamma m a b c d)) : P z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u,v,x,rfl⟩ := hw
    change P ((u * ge x.val) ⊗ₜ[Dq] v - u ⊗ₜ[Dq] (ge x.val * v)) = 0
    have he : P (lf (p := p) Sq (ge x.val)) = P (rt (p := p) Sq (ge x.val)) := same_gamma m h x.val x.property
    rw [tensor_factors,tensor_factors,map_sub,map_mul (lf (p := p) Sq),map_mul (rt (p := p) Sq)]
    simp only [map_mul P,he,mul_assoc,sub_self]
  | zero => exact map_zero _
  | add x y _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | smul r u _ hu => rw [Algebra.smul_def r u,map_mul,hu,mul_zero]

end PrimeGrid
