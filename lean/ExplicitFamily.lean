module

public import PowerOrders
public import AlgebraicParameters
public import ArbitraryOrder

/-!
The rank-six family from explicit algebraic powers. The full torsion
has the prescribed order on each summand and embeds after reduction.
The second construction allows an arbitrary list of exponents.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open AllOrders AddCommGroup PlaneDiagonal Module

theorem all_after_reduction {m : ℕ} (hm : 0 < m) {Y : Type} [AddCommGroup Y]
    (e : (ℕ →₀ ZMod m) ≃+ ↥(torsion Y)) (x : ℕ →₀ ZMod m) (hx : x ≠ 0)
    (w : Y) : (e x).val ≠ m • w := by
  have ht (y : torsion Y) : m • y = 0 := by
    obtain ⟨z,rfl⟩ := e.surjective y
    have hz : m • z = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul,hz,map_zero]
  intro he
  have hw : w ∈ torsion Y := by
    rw [mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨m*m,mul_pos hm hm,?_⟩
    rw [mul_smul,← he]
    exact congrArg Subtype.val (ht (e x))
  exact hx (e.injective (by
    rw [map_zero]
    exact Subtype.ext (he.trans (congrArg Subtype.val (ht ⟨w,hw⟩)))))

@[implicit_reducible] def pairTwo : Unique (AxisWedges.Pairs 2) where
  default := ⟨(0,1),by decide⟩
  uniq := by
    rintro ⟨⟨i,j⟩,h⟩
    apply Subtype.ext
    change i < j at h
    change (i,j) = (0,1)
    exact Prod.ext (show i = 0 by omega) (show j = 1 by omega)

def sixEquiv : Multiplicative (Fin 6 → ℤ) ≃* Multiplicative (Word 2) :=
  AddEquiv.toMultiplicative (AddEquiv.arrowCongr
    (Fintype.equivFinOfCardEq (α := Index 2) (by simp [Index,Tail])).symm (AddEquiv.refl ℤ))

def same (k : ℕ) : Fin 2 → ℕ := fun _ => k

def pairFactor (p k : ℕ) : ZMod (p^k) ≃+ Factors p (same k) := by
  let : Unique (AxisWedges.Pairs 2) := pairTwo
  let aux (b : ℕ) (h : k = b) : ZMod (p^k) ≃+ (AxisWedges.Pairs 2 → ZMod (p^b)) := by
    subst b
    exact (AddEquiv.funUnique (AxisWedges.Pairs 2) (ZMod (p^k))).symm
  exact aux (min k k) (min_self k).symm

variable {p : ℕ} [hp : Fact p.Prime] (t : PadicInt p)
local notation "D" => PadicInt p
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 340000

theorem rank_six (h : Independent t 2) (k : ℕ) :
    let Γ := group t (same k)
    Γ.FG ∧ Dense (Γ : Set (Plane p)) ∧ Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
    finrank ℤ (lattice Γ) = 6 ∧
    ∃ f : (ℕ →₀ ZMod (p^k)) ≃+ ↥(torsion (M Γ)),
      ∀ u, u ≠ 0 → ∀ w, (f u).val ≠ (p^k) • w := by
  obtain ⟨hg,hd,⟨r⟩,hr,⟨g⟩⟩ := all_exponents t (same k) h
  let f := ((Finsupp.domCongr (M := ZMod (p^k)) Nat.pairEquiv.symm).trans
    (Finsupp.mapRange.addEquiv (pairFactor p k))).trans g
  exact ⟨hg,hd,⟨sixEquiv.trans r⟩,hr,f,all_after_reduction (pow_pos hp.out.pos _) f⟩

theorem group_span {n : ℕ} (a : Fin n → ℕ) :
    group t a = Subgroup.closure (Set.range (Multiplicative.ofAdd ∘ embed t a ∘ basis n)) := by
  have he : lattice (group t a) =
      lattice (Subgroup.closure (Set.range (Multiplicative.ofAdd ∘ embed t a ∘ basis n))) := by
    rw [lattice_closure,← Set.range_comp,image_range,LinearMap.range_eq_map]
    rw [← (basis n).span_eq,LinearMap.map_span,← Set.range_comp]
    rfl
  ext y
  change y.toAdd ∈ lattice (group t a) ↔ y.toAdd ∈
    lattice (Subgroup.closure (Set.range (Multiplicative.ofAdd ∘ embed t a ∘ basis n)))
  rw [he]

theorem six_range (k : ℕ) :
    Set.range (Multiplicative.ofAdd ∘ embed t (same k) ∘ basis 2) =
      six (p^k) t (-(t^3)) (t^2) (-(t^6)) := by
  let v := Multiplicative.ofAdd ∘ embed t (same k) ∘ basis 2
  have x : v (.inl false) = hor 1 := by simp [v,axes,hor,coordAxis]
  have y : v (.inl true) = ver 1 := by simp [v,axes,ver,coordAxis]
  have u (i : Fin 2) :
      v (.inr (.inl i)) = hor (t^i.succ.val * ((p^k : ℕ) : D)) := by
    simp [v,u_image,A,same,hor,mul_comm]
  have w (i : Fin 2) :
      v (.inr (.inr i)) = hor (t^i.succ.val) * ver (t^(3*i.succ.val)) := by
    simp [v,w_image,A,B,hor,ver,← ofAdd_add]
  have he : Set.range v = {v (.inl false),v (.inl true),v (.inr (.inl 0)),v (.inr (.inl 1)),
      v (.inr (.inr 0)),v (.inr (.inr 1))} := by
    ext g
    constructor
    · rintro ⟨(i|i|i),rfl⟩
      · cases i <;> simp
      · fin_cases i <;> simp
      fin_cases i <;> simp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> exact Set.mem_range_self _
  rw [he,x,y,u,u,w,w]
  norm_num [six]

theorem explicit_six (k : ℕ) :
    group t (same k) = gamma (p^k) t (-(t^3)) (t^2) (-(t^6)) := by
  rw [group_span,six_range]
  rfl

/-- Choose a single algebraic parameter before the exponent. For these
six generators, the embedding modulo the order covers all the torsion
before reduction. The minus signs match the earlier definition of gamma. -/
theorem explicit_family (p : ℕ) [Fact p.Prime] :
    ∃ t : PadicInt p, Independent t 2 ∧
      (∃ q c : ℕ, q.Prime ∧ 9 ≤ q ∧ t^q = (c : PadicInt p)) ∧
      ∀ k : ℕ, 0 < k →
        let Γ := gamma (p^k) t (-(t^3)) (t^2) (-(t^6))
        Γ.FG ∧ Dense (Γ : Set (Plane p)) ∧ Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
        finrank ℤ (lattice Γ) = 6 ∧
        ∃ f : (ℕ →₀ ZMod (p^k)) ≃+ ↥(torsion (M Γ)),
          ∀ u, u ≠ 0 → ∀ w, (f u).val ≠ (p^k) • w := by
  obtain ⟨q,c,z,hq,_,hn,hz,_,hi⟩ := degree_example p 2
  refine ⟨z,hi,⟨q,c,hq,hn,hz⟩,fun k _ => ?_⟩
  rw [← explicit_six]
  exact rank_six z hi k

/-- The elementary divisor prescription, with the algebraic parameter
chosen before the whole multiplier list. -/
theorem realize (p n : ℕ) [Fact p.Prime] :
    ∃ t : PadicInt p, Independent t n ∧ ∀ a : Fin n → ℕ,
      (group t a).FG ∧ Dense (group t a : Set (Plane p)) ∧
      Nonempty (Multiplicative (Word n) ≃* group t a) ∧
      finrank ℤ (lattice (group t a)) = 2 + 2*n ∧
      Nonempty (((ℕ × ℕ) →₀ Factors p a) ≃+ torsion (M (group t a))) := by
  obtain ⟨_,_,z,_,_,_,_,_,hi⟩ := degree_example p n
  exact ⟨z,hi,fun a => all_exponents z a hi⟩

end PowerPlane
end
