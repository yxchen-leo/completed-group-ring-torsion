module

public import TranslationKernel
public import ProEnvelope
public import ArbitraryOrder
public import Mathlib.Tactic.FinCases

/-!
# A single envelope for all orders at a fixed prime
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct AllOrders Filter Topology
variable {p b : ℕ} [hp : Fact p.Prime]
open CompletedMaps
attribute [local instance 2000] tensorGroup tensorMonoid tensorModule
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

variable (u v y z : ℤ_[p])

def ordered (e : ℕ) : Fin 6 → Plane p :=
  ![hor 1,ver 1,hor (u*((p^e : ℕ) : ℤ_[p])),hor (y*((p^e : ℕ) : ℤ_[p])),
    hor u * ver (-v),hor y * ver (-z)]

theorem ordered_range (e : ℕ) :
    Set.range (ordered u v y z e) = six (p^e) u v y z := by
  simp [Set.ext_iff,ordered,six,Matrix.range_cons, or_comm,or_left_comm,or_assoc]

theorem ordered_dense (e : ℕ) :
    Dense (Subgroup.closure (Set.range (ordered u v y z e)) : Set (Plane p)) :=
  (ordered_range u v y z e).symm ▸ (show Dense
    (Subgroup.closure (six (p^e) u v y z) : Set (Plane p)) from gamma_dense _ _ _ _ _)

theorem scaled (m : ℕ) : hor (u * (m : ℤ_[p])) = hor u ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,mul_zero,pow_zero]; rfl
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,hor_add,ih,pow_succ]

theorem divisible_diff {e f t : ℕ} (he : t ≤ e) (hf : t ≤ f) :
    ∃ x : Plane p, hor (u*((p^e : ℕ) : ℤ_[p])) / hor (u*((p^f : ℕ) : ℤ_[p])) = x^(p^t) :=
  ⟨hor u ^ (p^(e-t)) / hor u ^ (p^(f-t)), by
    rw [scaled,scaled,div_pow,← pow_mul,← pow_mul,← pow_add,← pow_add,
      Nat.sub_add_cancel he,Nat.sub_add_cancel hf]⟩

theorem rel_cons {A : Type} {n : ℕ} {x y : A} {a b : Fin n → A}
    {R : A → A → Prop} (h : R x y) (h' : ∀ j, R (a j) (b j)) (i : Fin (n+1)) :
    R (Matrix.vecCons x a i) (Matrix.vecCons y b i) :=
  Fin.cases h (fun j => h' j) i

theorem ordered_diff {e f t : ℕ} (he : t ≤ e) (hf : t ≤ f) (i : Fin 6) :
    ∃ x : Plane p, ordered u v y z e i / ordered u v y z f i = x^(p^t) := by
  let R (a b : Plane p) := ∃ x : Plane p, a / b = x^(p^t)
  have h (a : Plane p) : R a a := ⟨1,(div_self' a).trans (one_pow _).symm⟩
  change R (ordered u v y z e i) (ordered u v y z f i)
  unfold ordered
  exact rel_cons (h _) (rel_cons (h _) (rel_cons (divisible_diff u he hf)
    (rel_cons (divisible_diff y he hf) (fun _ => h _)))) i

theorem ordered_copies {u v y z : ℤ_[p]} (h : Chosen p u v y z) (e : ℕ) (he : 0 < e) :
    Survival.Copies (T ℤ_[p] (Subgroup.closure (Set.range (ordered u v y z e)))) (p^e) := by
  rw [ordered_range]
  obtain ⟨f,hf,_⟩ := (chosen_family h e he).2.2.2
  let E := (ordinary ℤ_[p] (gamma (p^e) u v y z)).symm
  exact ⟨E.toLinearMap.toAddMonoidHom.comp f,E.injective.comp hf⟩

theorem within_pair {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x y : G) : let H := Subgroup.closure ({x,y} : Set G)
    ∃ a b : H.topologicalClosure, withinGroup H = Subgroup.closure {a,b} := by
  let H := Subgroup.closure ({x,y} : Set G)
  let a : H.topologicalClosure :=
    ⟨x,H.le_topologicalClosure (Subgroup.subset_closure (Set.mem_insert _ _))⟩
  let b : H.topologicalClosure :=
    ⟨y,H.le_topologicalClosure (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))⟩
  refine ⟨a,b,Subgroup.map_injective H.topologicalClosure.subtype_injective ?_⟩
  rw [withinGroup, Subgroup.map_subgroupOf_eq_of_le H.le_topologicalClosure,
    MonoidHom.map_closure,Set.image_pair]
  rfl

def Realizes (G : Type) [Group G] [TopologicalSpace G] (p : ℕ) [Fact p.Prime] (a : ℕ) :
    Prop :=
  ∃ Γ : Subgroup G, (∃ x y : G, Γ = Subgroup.closure {x,y}) ∧
    Dense (Γ : Set G) ∧ Survival.Copies (T ℤ_[p] Γ) (p^a)

theorem at_order {u v y z : ℤ_[p]} (h : Chosen p u v y z)
    (hN : 6 ≤ N p b) (a : ℕ) (ha : 0 < a) :
    Realizes (envelope p b (ordered u v y z (a+cost p b))) p a := by
  let e := a + cost p b
  let g := ordered u v y z e
  let H := generated (zed p b) g (tick p)
  refine ⟨withinGroup H,within_pair _ _,dense_within _,?_⟩
  exact two_copies (zed p b) g (tick p) ha hN (ordered_dense _ _ _ _ _)
    (kernel_open _) (ordered_copies h e (Nat.add_pos_left ha _))

theorem same_envelope (hN : 6 ≤ N p b) {e f : ℕ} (he : b+2 ≤ e) (hf : b+2 ≤ f) :
    envelope p b (ordered u v y z e) = envelope p b (ordered u v y z f) :=
  ambient_fixed _ _ _ hN (ordered_dense _ _ _ _ _) _
    (ordered_dense _ _ _ _ _) (ordered_diff u v y z he hf)

theorem uniform_orders {u v y z : ℤ_[p]} (h : Chosen p u v y z) (hN : 6 ≤ N p b)
    (a : ℕ) (ha : 0 < a) : Realizes (envelope p b (ordered u v y z (b+2))) p a :=
  Eq.mp (congrArg (fun H : Subgroup (Space p b) => Realizes H p a)
    (same_envelope u v y z hN (cost_ge.trans (Nat.le_add_left (cost p b) a)) le_rfl))
    (at_order h hN a ha)

theorem fixed_envelope (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
      IsMulTorsionFree G ∧
      (∃ K : Subgroup G, IsOpen (K : Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧
      ∀ a : ℕ, 0 < a → Realizes G p a := by
  obtain ⟨u,v,y,z,h⟩ := choose_all p
  let g := ordered u v y z (3+2)
  let H := envelope p 3 g
  exact ⟨H,inferInstance,inferInstance,inferInstance,
    compact_closure (generated (zed p 3) g (tick p)),inferInstance,inferInstance,
    pro_sub H, torsion_free g,virtual H,uniform_orders h (size_b p)⟩

theorem fixed_two (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
      IsMulTorsionFree G ∧
      (∃ K : Subgroup G, IsOpen (K : Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧
      ∀ a : ℕ, 0 < a → ∃ Γ : Subgroup G, (∃ x y : G, Γ = Subgroup.closure {x,y}) ∧
        Dense (Γ : Set G) ∧ ∃ f : (ℕ →₀ ZMod (p^a)) →+ T ℤ_[p] Γ, Function.Injective f :=
  fixed_envelope p

theorem cost_two : cost 2 3 = 480 ∧ 1 + cost 2 3 = 481 :=
  ⟨size_two.2.2.2,by decide⟩

end

end TwoGenerators
