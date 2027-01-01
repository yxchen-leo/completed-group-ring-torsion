module

public import IntegralTensors
public import TensorUniversal

/-!
# A countable direct sum in the group-ring tensor product
-/

@[expose] public section

namespace AllOrders
open PadicBalance TensorProduct
noncomputable section
open OMA.S_mo_300445 Topology Filter
open scoped Padic TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]

theorem descend_nonzero {D E R : Type} [CommRing D] [CommRing E] [CommRing R]
    (Q : D →+* E) (P : D →+* R) (hQ : Function.Surjective Q)
    (hker : ∀ x, Q x = 0 → P x = 0) {m : ℕ} (hm : (m:R) = 0)
    {z : D} (hz : P z ≠ 0) : ∀ w, Q z ≠ m • w := by
  intro w hw
  obtain ⟨v,rfl⟩ := hQ w
  have h := hker (z - m • v) (by rw [map_sub, map_nsmul, hw, sub_self])
  exact hz (by simpa only [map_sub, map_nsmul, nsmul_eq_mul, map_mul,
    map_natCast, hm, zero_mul, sub_zero] using h)

theorem descend_grid {D E R B : Type} [CommRing D] [CommRing E] [CommRing R] [CommRing B]
    {m : ℕ} [CharP B m] (hm : 1 < m) (Q : D →+* E) (P : D →+* R)
    (hQ : Function.Surjective Q) (hker : ∀ x, Q x = 0 → P x = 0) (hR : (m:R) = 0)
    (x y : D) (hg : ∀ i j : ℕ, ∃ z : D,
      (∀ n : ℕ, (n:B) ≠ 0 → P (n • (x^i * y^j * z)) ≠ 0) ∧
      Q x^(i+1) * Q z = 0 ∧ Q y^(j+1) * Q z = 0 ∧ (m:E)*Q z = 0) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ E, Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w, f u ≠ m • w := by
  choose z hz hxy using hg
  refine (direct_sum_shifts m hm (Q x) (Q y) (fun t => Q (z t.1 t.2))
    (fun t => (nsmul_eq_mul m _).trans (hxy t.1 t.2).2.2)
    (fun i j => (hxy i j).1) (fun i j => (hxy i j).2.1) ?_).elim fun f hf => ⟨f,hf.2⟩
  intro i j c hpos hlt
  simpa only [map_nsmul, map_mul, map_pow] using
    descend_nonzero Q P hQ hker hR (hz i j c
      (mt (CharP.cast_eq_zero_iff B m c).mp (Nat.not_dvd_of_pos_of_lt hpos hlt)))

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

abbrev ST (p : ℕ) [Fact p.Prime] := Complete p ⊗[ℤ_[p]] Complete p

/-- The literal algebraic tensor, with the action induced by the subgroup. -/
abbrev M (H : Subgroup (Plane p)) :=
  Complete p ⊗[MonoidAlgebra ℤ_[p] H] Complete p

def quotient (H : Subgroup (Plane p)) : ST p →+* M H :=
  (Algebra.TensorProduct.mapOfCompatibleSMul (MonoidAlgebra ℤ_[p] H)
    ℤ_[p] ℤ_[p] (Complete p) (Complete p)).toRingHom

theorem quotient_onto (H : Subgroup (Plane p)) : Function.Surjective (quotient H) :=
  TensorBalance.onto ℤ_[p] H

theorem quotient_ker (H : Subgroup (Plane p)) (z : ST p) :
    quotient H z = 0 ↔ z ∈ balancedRelations ℤ_[p] H :=
  (LinearMap.mem_ker (f := TensorBalance.project ℤ_[p] (MonoidAlgebra ℤ_[p] H)
    (Complete p))).symm.trans (by rw [TensorBalance.kernel])

local instance tensorCommRing (H : Subgroup (Plane p)) : CommRing (M H) :=
  inferInstanceAs (CommRing (Complete p ⊗[MonoidAlgebra ℤ_[p] H] Complete p))

theorem quotient_generator {H : Subgroup (Plane p)} {x : Plane p} (hx : x ∈ H) :
    quotient H (lf p (Complete p) (ge x)) = quotient H (rt p (Complete p) (ge x)) := by
  rw [← sub_eq_zero, ← map_sub, quotient_ker]
  refine Submodule.subset_span ⟨1,1,⟨x,hx⟩,?_⟩
  rw [one_mul, mul_one]
  rfl

theorem quotient_binds (m : ℕ) (a b c d : ℤ_[p]) :
    let P := quotient (gamma m a b c d)
    Binds m (P.comp (lf p (Complete p))) (P.comp (rt p (Complete p))) (fun t => ge (hor t)) (fun t => ge (ver t))
      a b c d := by
  intro P
  have h (x : (Plane p)) (hx : x ∈ six m a b c d) :
      P.comp (lf p (Complete p)) (ge x) = P.comp (rt p (Complete p)) (ge x) :=
    quotient_generator (Subgroup.subset_closure hx)
  refine ⟨h _ (by simp [six]),h _ (by simp [six]),h _ (by simp [six]),h _ (by simp [six]),?_,?_⟩
  · rw [← map_mul]
    exact h _ (by simp [six])
  · rw [← map_mul]
    exact h _ (by simp [six])

variable {T : Type} [CommRing T]

theorem same_inv {L R : (Complete p) →+* T} {x : (Plane p)} (h : L (ge x) = R (ge x)) :
    L (ge (x⁻¹)) = R (ge (x⁻¹)) := by
  have hl : L (ge (x⁻¹)) * L (ge x) = 1 := by rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  have hr : R (ge x) * R (ge (x⁻¹)) = 1 := by rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  calc
    _ = L (ge (x⁻¹)) * (R (ge x)*R (ge (x⁻¹))) := by rw [hr,mul_one]
    _ = _ := by rw [← h,← mul_assoc,hl,one_mul]

theorem same_gamma {L R : (Complete p) →+* T} {m : ℕ} {a b c d : ℤ_[p]}
    (h : Binds m L R (fun t => ge (hor t)) (fun t => ge (ver t)) a b c d)
    (x : (Plane p)) (hx : x ∈ gamma m a b c d) : L (ge x) = R (ge x) := by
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

theorem tensor_factors (a b : (Complete p)) : a ⊗ₜ[ℤ_[p]] b = lf p (Complete p) a * rt p (Complete p) b := by
  change _ = (a ⊗ₜ[ℤ_[p]] (1:(Complete p))) * ((1:(Complete p)) ⊗ₜ[ℤ_[p]] b)
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

set_option synthInstance.maxSize 512 in
theorem vanish_bal {m : ℕ} {a b c d : ℤ_[p]} (P : ST p →+* T)
    (h : Binds m (P.comp (lf p (Complete p))) (P.comp (rt p (Complete p))) (fun t => ge (hor t)) (fun t => ge (ver t))
      a b c d) {z : ST p} (hz : z ∈ balancedRelations ℤ_[p] (gamma m a b c d)) : P z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u,v,x,rfl⟩ := hw
    change P ((u * ge x.val) ⊗ₜ[ℤ_[p]] v - u ⊗ₜ[ℤ_[p]] (ge x.val * v)) = 0
    have he : P (lf p (Complete p) (ge x.val)) = P (rt p (Complete p) (ge x.val)) := same_gamma h x.val x.property
    rw [tensor_factors,tensor_factors,map_sub,map_mul (lf p (Complete p)),map_mul (rt p (Complete p))]
    simp only [map_mul P,he,mul_assoc,sub_self]
  | zero => exact map_zero _
  | add x y _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | smul r u _ hu => rw [Algebra.smul_def r u,map_mul,hu,mul_zero]

set_option maxHeartbeats 950000 in
theorem embed_for {a b c d : ℤ_[p]} (h : Chosen p a b c d) (e : ℕ) (he : 0 < e) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod (p^e)) →+ M (gamma (p^e) a b c d),
      Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w, f u ≠ (p^e) • w := by
  have hz := CharP.cast_eq_zero (Coeff p e) (p^e)
  obtain ⟨I,P,hP,hgrid⟩ := grid_survives (p := p) (S := Complete p)
    (B := Coeff p e) (a := a) (b := b) (c := c) (d := d)
    (f := fun z => ge (hor z)) (g := fun z => ge (ver z))
    hz ((Nat.cast_pow p e).symm.trans hz) int_hor int_ver jets_hor jets_ver (rho p e)
    (rho_hor p e) (rho_ver p e) (axisX p e) (axisY p e) (h e)
  refine descend_grid (B := Coeff p e) (D := ST p) (R := PlaneRing (Coeff p e) ⧸ I)
    (E := M (gamma (p^e) a b c d))
    (Nat.one_lt_pow he.ne' hp.out.one_lt) (quotient (gamma (p^e) a b c d)) P (quotient_onto _)
    (fun z hz' => vanish_bal (p := p) (T := PlaneRing (Coeff p e) ⧸ I) (m := p^e)
      (a := a) (b := b) (c := c) (d := d) P hP ((quotient_ker _ z).mp hz'))
    ((map_natCast (Ideal.Quotient.mk I) (p^e)).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((plane_cast hz).symm ▸ I.zero_mem)))
    (lf p (Complete p) (ge (hor 1)-1)) (lf p (Complete p) (ge (ver 1)-1)) ?_
  exact fun i j => (hgrid i j).elim fun z h₁ =>
    ⟨z,h₁.1,h₁.2 (M (gamma (p^e) a b c d)) (quotient (gamma (p^e) a b c d))
      (quotient_binds _ a b c d)⟩

theorem countable_sum {m : ℕ} {A : Type} [AddCommGroup A]
    (h : ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ A,
      Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w, f u ≠ m • w) :
    ∃ f : (ℕ →₀ ZMod m) →+ A,
      Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w, f u ≠ m • w :=
  let e := Finsupp.domCongr (M := ZMod m) Nat.pairEquiv.symm
  h.elim fun f hf =>
    ⟨f.comp e.toAddMonoidHom, hf.1.comp e.injective,
      fun u hu => hf.2 (e u) (fun hz => hu (e.injective (hz.trans (map_zero e).symm)))⟩

/-- Uniform version, keeping the parameters fixed as the order varies. -/
theorem chosen_family {a b c d : ℤ_[p]} (h : Chosen p a b c d) (e : ℕ) (he : 0 < e) :
    let Γ := gamma (p^e) a b c d
    Group.FG Γ ∧ Dense (Γ : Set (Plane p)) ∧ Nonempty (Zsix ≃* Γ) ∧
    ∃ f : (ℕ →₀ ZMod (p^e)) →+ M Γ, Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w, f u ≠ (p^e) • w :=
  ⟨gamma_fg _ _ _ _ _, gamma_dense _ _ _ _ _,
    gamma_rank (pow_pos hp.out.pos e) (h e).1 (h e).2.1 (h e).2.2.1 (h e).2.2.2.1,
    countable_sum (embed_for h e he)⟩

/-- Theorem 1. For every prime and every positive exponent, an ordinary
group-ring tensor on the p-adic plane contains a countable direct sum
of cyclic groups. This sum even embeds after reduction modulo p^e. -/
theorem arbitrary_order (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) :
    IsMulTorsionFree (Plane p) ∧
    (∀ U : OpenNormalSubgroup (Plane p), IsPGroup p (Plane p ⧸ U.toSubgroup)) ∧
    ∃ Γ : Subgroup (Plane p), Group.FG Γ ∧ Dense (Γ : Set (Plane p)) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ f : (ℕ →₀ ZMod (p^e)) →+
          (Completed ℤ_[p] (Plane p) ⊗[MonoidAlgebra ℤ_[p] Γ] Completed ℤ_[p] (Plane p)),
        Function.Injective f ∧ ∀ u, u ≠ 0 → ∀ w, f u ≠ (p^e) • w :=
  ⟨inferInstance,pro_p,
    (choose_all p).elim fun a ha => ha.elim fun b hb => hb.elim fun c hc =>
      hc.elim fun d h => ⟨gamma (p^e) a b c d,chosen_family h e he⟩⟩

end

end AllOrders
