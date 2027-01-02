module

public import GroupWords

/-!
Generation of integral basis changes. Minimize the sum of absolute
coordinates of the next target vector while keeping previously matched
indices fixed. Two nonzero free coordinates would allow a decrease.
-/

@[expose] public section
noncomputable section
namespace BasisMoves
open Module
variable {R G J : Type} [CommRing R] [AddCommGroup G] [Module R G]
    (b : Basis J R G) {i j : J} (h : i ≠ j) (s : R)
open scoped Classical

def shearMap (i j : J) : G →ₗ[R] G := LinearMap.id + (b.coord i).smulRight (s • b j)

theorem shear_apply (x : G) : shearMap b s i j x = x + (b.repr x i * s) • b j := by
  rw [shearMap,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    Basis.coord_apply,mul_smul]

include h in
theorem shear_cancel (x : G) : shearMap b (-s) i j (shearMap b s i j x) = x := by
  rw [shear_apply,shear_apply,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
    Basis.repr_self_apply,ite_eq_right h.symm,smul_zero,add_zero,mul_neg,neg_smul,add_neg_cancel_right]

def shear : Basis J R G := b.map
  (LinearEquiv.ofLinearMap (shearMap b s i j) (shearMap b (-s) i j)
    (LinearMap.ext fun x => by simpa only [neg_neg,LinearMap.comp_apply,LinearMap.id_apply] using shear_cancel b h (-s) x)
    (LinearMap.ext (shear_cancel b h s)))

theorem shear_at : shear b h s i = b i + s • b j := by
  change shearMap b s i j (b i) = _
  rw [shear_apply,Basis.repr_self_apply,ite_eq_left rfl,one_mul]

theorem shear_other {k : J} (hk : k ≠ i) : shear b h s k = b k := by
  change shearMap b s i j (b k) = _
  rw [shear_apply,Basis.repr_self_apply,ite_eq_right hk,zero_mul,zero_smul,add_zero]

theorem shear_repr (x : G) : (shear b h s).repr x j = b.repr x j - b.repr x i * s := by
  change b.repr (shearMap b (-s) i j x) j = _
  rw [shear_apply,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Basis.repr_self_apply,
    ite_eq_left rfl,smul_eq_mul,mul_one,mul_neg,sub_eq_add_neg]

theorem shear_repr_other (x : G) {k : J} (hk : k ≠ j) :
    (shear b h s).repr x k = b.repr x k := by
  change b.repr (shearMap b (-s) i j x) k = _
  rw [shear_apply,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Basis.repr_self_apply,
    ite_eq_right hk.symm,smul_zero,add_zero]

end BasisMoves
end

noncomputable section
namespace BasisMoves
open Module
open scoped Classical
variable {G J : Type} [AddCommGroup G] [Fintype J]
    (P : Basis J ℤ G → Prop) (t : Basis J ℤ G) (S : Finset J)

def Cost (b : Basis J ℤ G) (x : G) : ℕ := ∑ i, (b.repr x i).natAbs

theorem decrease {m n : ℤ} (h : n ≠ 0) (h' : n.natAbs ≤ m.natAbs) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (m - n*s).natAbs < m.natAbs := by
  by_cases h₀ : (m-n).natAbs < m.natAbs
  · exact ⟨1,Or.inl rfl,by rwa [mul_one]⟩
  exact ⟨-1,Or.inr rfl,by rw [mul_neg_one]; omega⟩

theorem cost_drop (b : Basis J ℤ G) (x : G) {i j : J} (h : i ≠ j)
    {s : ℤ} (hs : (b.repr x j - b.repr x i*s).natAbs < (b.repr x j).natAbs) :
    Cost (shear b h s) x < Cost b x := by
  have h₀ : ((shear b h s).repr x j).natAbs < (b.repr x j).natAbs := by
    rw [shear_repr]
    exact hs
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ j,h₀⟩
  intro k _
  by_cases hk : k = j
  · exact hk.symm ▸ h₀.le
  exact le_of_eq (congrArg Int.natAbs (shear_repr_other _ _ _ _ hk))

def Matches (b : Basis J ℤ G) := P b ∧ ∀ i ∈ S, b i = t i

theorem smallest (x : G) (h : ∃ b, Matches P t S b) :
    ∃ b, Matches P t S b ∧ ∀ c, Matches P t S c → Cost b x ≤ Cost c x := by
  have he : ∃ n, ∃ b, Matches P t S b ∧ Cost b x = n := by
    obtain ⟨b,hb⟩ := h
    exact ⟨_,b,hb,rfl⟩
  obtain ⟨b,hb,hh⟩ := Nat.find_spec he
  exact ⟨b,hb,fun c hc => hh ▸ Nat.find_min' he ⟨c,hc,rfl⟩⟩

variable (hs : ∀ b, P b → ∀ {i j : J} (h : i ≠ j) (s : ℤ), (s = 1 ∨ s = -1) → P (shear b h s))

include hs in
theorem minimal_coord {b : Basis J ℤ G} (hb : Matches P t S b) (x : G)
    (hm : ∀ c, Matches P t S c → Cost b x ≤ Cost c x)
    {i : J} (hi : i ∉ S) (hx : b.repr x i ≠ 0) (j : J) (hj : i ≠ j) :
    (b.repr x j).natAbs < (b.repr x i).natAbs := by
  by_contra! hd
  obtain ⟨s,hu,hc⟩ := decrease hx hd
  refine (cost_drop b x hj hc).not_ge (hm _ ⟨hs b hb.1 hj s hu,fun k hk => ?_⟩)
  rw [shear_other _ _ _ (show k ≠ i from fun e => hi (e ▸ hk)),hb.2 _ hk]

theorem coord_sum {b : Basis J ℤ G} (hb : Matches P t S b) (i : J) (hi : i ∉ S) :
    ∑ j, b.repr (t i) j * t.repr (b j) i = 1 ∧ ∀ j ∈ S, t.repr (b j) i = 0 := by
  constructor
  · have h := congrArg (t.coord i) (b.sum_repr (t i))
    simpa only [map_sum,map_smul,Basis.coord_apply,smul_eq_mul,Basis.repr_self_apply,
      ite_true] using h
  intro j hj
  rw [hb.2 j hj,Basis.repr_self_apply,ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]

include hs in
theorem primitive {b : Basis J ℤ G} (hb : Matches P t S b) (i : J) (hi : i ∉ S)
    (hm : ∀ c, Matches P t S c → Cost b (t i) ≤ Cost c (t i)) :
    ∃ k ∉ S, t i = b k ∨ t i = -b k := by
  have ht := coord_sum P t S hb i hi
  have he : ∃ k ∉ S, b.repr (t i) k ≠ 0 := by
    by_contra! hz
    apply (one_ne_zero : (1:ℤ) ≠ 0)
    rw [← ht.1]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j ∈ S
    · rw [ht.2 j h,mul_zero]
    rw [hz j h,zero_mul]
  obtain ⟨k,hk,h⟩ := he
  have h₀ := minimal_coord P t S hs hb _ hm hk h
  have hu : IsUnit (b.repr (t i) k) := by
    apply IsUnit.of_mul_eq_one (t.repr (b k) i)
    refine Eq.trans ?_ ht.1
    symm
    rw [Finset.sum_eq_single k]
    · intro j _ hne
      by_cases hj : j ∈ S
      · rw [ht.2 j hj,mul_zero]
      have hz : b.repr (t i) j = 0 := by
        by_contra h'
        exact (h₀ _ hne.symm).not_ge
          (minimal_coord P t S hs hb _ hm hj h' k hne).le
      rw [hz,zero_mul]
    simp
  have hh : b.repr (t i) k • b k = t i := by
    refine Eq.trans ?_ (b.sum_repr (t i))
    symm
    rw [Finset.sum_eq_single k]
    · intro j _ hj
      have hz := h₀ j hj.symm
      have : b.repr (t i) j = 0 := by
        rcases Int.isUnit_iff.mp hu with h|h <;> omega
      rw [this,zero_smul]
    simp
  refine ⟨k,hk,?_⟩
  rcases Int.isUnit_iff.mp hu with h|h
  · rw [h,one_smul] at hh
    exact .inl hh.symm
  rw [h,neg_one_smul] at hh
  exact .inr hh.symm

variable (hn : ∀ b, P b → ∀ k : J, ∃ c, P c ∧ c k = -b k ∧ ∀ j, j ≠ k → c j = b j)
    (hr : ∀ b, P b → ∀ e : J ≃ J, P (b.reindex e))

include hs hn hr in
theorem insert (i : J) (hi : i ∉ S) (h : ∃ b, Matches P t S b) :
    ∃ b, Matches P t (Insert.insert i S) b := by
  obtain ⟨b,hb,hm⟩ := smallest P t S (t i) h
  obtain ⟨k,hk,hc⟩ := primitive P t S hs hb i hi hm
  have hx : ∃ c, Matches P t S c ∧ c k = t i := by
    rcases hc with h'|h'
    · exact ⟨_,hb,h'.symm⟩
    obtain ⟨c,hh,he,hc⟩ := hn _ hb.1 k
    refine ⟨c,⟨hh,fun j hj => ?_⟩,he.trans h'.symm⟩
    rw [hc _ (show j ≠ k from fun e => hk (e ▸ hj)),hb.2 _ hj]
  obtain ⟨c,hh,he⟩ := hx
  refine ⟨_,hr _ hh.1 (Equiv.swap i k),?_⟩
  intro j hj
  rw [Basis.reindex_apply,Equiv.symm_swap]
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [Equiv.swap_apply_left,he]
  rw [Equiv.swap_apply_of_ne_of_ne (show j ≠ i from fun e => hi (e ▸ hj))
    (show j ≠ k from fun e => hk (e ▸ hj)),hh.2 j hj]

include hs hn hr in
/-- A property preserved by signed elementary operations and permutations
passes from any one integral basis to every other integral basis. -/
theorem basis_induction (h : ∃ b, P b) : P t := by
  have H (s : Finset J) : ∃ b, Matches P t s b := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨b,hb⟩ := h
      exact ⟨b,hb,by simp⟩
    | insert i s hi ih => exact insert P t s hs hn hr i hi ih
  obtain ⟨b,hb,he⟩ := H Finset.univ
  have ht : b = t := by ext i; exact he i (Finset.mem_univ _)
  exact ht ▸ hb

end BasisMoves
end
