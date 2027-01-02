module

public import PrimitiveDirections

/-!
Density supplies two members of any integral basis whose determinant
is a unit. Reindex them first and choose an integral coordinate frame.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module

variable {p : ℕ} [hp : Fact p.Prime] {G J : Type} [AddCommGroup G]

local notation "D" => PadicInt p
def area (x y : D × D) : D := x.1 * y.2 - x.2 * y.1

theorem closed_nonunits (p : ℕ) [Fact p.Prime] :
    IsClosed ((IsLocalRing.maximalIdeal (PadicInt p)) : Set (PadicInt p)) := by
  have he : ((IsLocalRing.maximalIdeal (PadicInt p)) : Set (PadicInt p)) =
      {x | ‖x‖ ≤ (p : ℝ) ^ (-(1 : ℤ))} := by
    ext x
    change x ∈ IsLocalRing.maximalIdeal (PadicInt p) ↔ ‖x‖ ≤ _
    simpa only [PadicInt.maximalIdeal_eq_span_p,Int.natCast_one,pow_one] using
      (PadicInt.norm_le_pow_iff_mem_span_pow x 1).symm
  rw [he]
  exact isClosed_le continuous_norm continuous_const

theorem area_span (u : G →ₗ[ℤ] (D × D)) (b : Basis J ℤ G) (y : D × D)
    (h : ∀ j, area (u (b j)) y ∈ IsLocalRing.maximalIdeal D) (g : G) :
    area (u g) y ∈ IsLocalRing.maximalIdeal D := by
  have hg : g ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; exact h j
  | zero => simp [area]
  | add a c _ _ ha hc =>
    rw [map_add,show area (u a + u c) y = area (u a) y + area (u c) y by
      simp [area]; ring]
    exact Submodule.add_mem _ ha hc
  | smul n a _ ha =>
    rw [map_smul,show area (n • u a) y = n • area (u a) y by
      simp [area,zsmul_eq_mul]; ring]
    exact Submodule.smul_of_tower_mem _ _ ha

theorem area_swap (x y : D × D) : area x y = -area y x := by unfold area; ring

theorem unit_pair (u : G →ₗ[ℤ] (D × D)) (h : DenseRange u) (b : Basis J ℤ G) :
    ∃ i j, IsUnit (area (u (b i)) (u (b j))) := by
  by_contra! he
  let C := IsLocalRing.maximalIdeal D
  have hz : area ((1,0) : D × D) (0,1) ∈ C := by
    refine (h.prodMap h).induction_on (p := fun z => area z.1 z.2 ∈ C) ((1,0),(0,1)) ?_ ?_
    · exact (closed_nonunits p).preimage
        (show Continuous (fun z : (D × D) × (D × D) => area z.1 z.2) by unfold area; fun_prop)
    rintro ⟨x,y⟩
    refine area_span u b _ (fun i => ?_) x
    rw [area_swap]
    refine C.neg_mem (area_span u b _ (fun j => ?_) y)
    exact he j i
  simp [area,C] at hz

def twoColumns (x y : D × D) : (D × D) →ₗ[D] (D × D) where
  toFun v := v.1 • x + v.2 • y
  map_add' v w := by simp [add_smul]; abel
  map_smul' c v := by simp [smul_add,mul_smul]

theorem frame (x y : D × D) (h : IsUnit (area x y)) :
    ∃ f : (D × D) ≃ₗ[D] (D × D), f (coordAxis p false) = x ∧ f (coordAxis p true) = y := by
  let g (v : D × D) := (↑h.unit⁻¹ * area v y, ↑h.unit⁻¹ * area x v)
  have he : (↑h.unit⁻¹ : D) * area x y = 1 := Units.inv_mul h.unit
  have hg : Function.LeftInverse g (twoColumns x y) := by
    intro v
    have eq : g (twoColumns x y v) = (↑h.unit⁻¹ * area x y : D) • v := by
      apply Prod.ext <;> simp only [g,twoColumns,LinearMap.coe_mk,AddHom.coe_mk,area,
        Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    rw [eq,he,one_smul]
  have hf : Function.RightInverse g (twoColumns x y) := by
    intro v
    have eq : twoColumns x y (g v) = (↑h.unit⁻¹ * area x y : D) • v := by
      apply Prod.ext <;> simp only [g,twoColumns,LinearMap.coe_mk,AddHom.coe_mk,area,
        Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    rw [eq,he,one_smul]
  refine ⟨LinearEquiv.ofBijective (twoColumns x y) ⟨hg.injective,hf.surjective⟩,?_,?_⟩
  · change twoColumns x y (1,0) = x
    simp [twoColumns]
  · change twoColumns x y (0,1) = y
    simp [twoColumns]

theorem mark_two (i j : J) (hne : i ≠ j) :
    ∃ f : (Bool ⊕ {k : J // k ≠ i ∧ k ≠ j}) ≃ J,
       f (.inl false) = i ∧ f (.inl true) = j := by
  let u : Bool ⊕ {k : J // k ≠ i ∧ k ≠ j} → J :=
    Sum.elim (fun w => if w then j else i) Subtype.val
  have hu : Function.Injective u := by
    rintro (a|⟨a,ha,hb⟩) (b|⟨b,hc,hd⟩) <;> simp [u] <;> grind
  have hs : Function.Surjective u := by
    intro k
    by_cases a : k = i
    · exact ⟨.inl false,a.symm⟩
    by_cases b : k = j
    · exact ⟨.inl true,b.symm⟩
    exact ⟨.inr ⟨k,a,b⟩,rfl⟩
  exact ⟨Equiv.ofBijective u ⟨hu,hs⟩,rfl,rfl⟩

theorem dense_axes [Module.Finite ℤ G] [Module.Free ℤ G]
    (u : G →ₗ[ℤ] (D × D)) (h : DenseRange u) :
    ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I) (b : Basis (Bool ⊕ I) ℤ G)
      (f : (D × D) ≃ₗ[D] (D × D)), ∀ i, u (b (.inl i)) = f (coordAxis p i) := by
  let b := finBasis ℤ G
  obtain ⟨i,j,hij⟩ := unit_pair u h b
  have hn : i ≠ j := by
    rintro rfl
    exfalso
    rw [show area (u (b i)) (u (b i)) = 0 by unfold area; ring] at hij
    exact not_isUnit_zero hij
  obtain ⟨e,he,hf⟩ := mark_two i j hn
  obtain ⟨f,hx,hy⟩ := frame _ _ hij
  refine ⟨{k // k ≠ i ∧ k ≠ j},inferInstance,inferInstance,b.reindex e.symm,f,?_⟩
  intro z
  cases z <;> simp [Basis.reindex_apply,he,hf,hx,hy]

theorem continuous_frame (f : (D × D) ≃ₗ[D] (D × D)) : Continuous f := by
  have he (v : D × D) :
      f v = v.1 • f (coordAxis p false) + v.2 • f (coordAxis p true) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [coordAxis,Prod.smul_mk]
  rw [show ⇑f = _ from funext he]
  fun_prop

end PlaneDiagonal
end
