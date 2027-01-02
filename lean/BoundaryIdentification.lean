module

public import TransportLines
public import LineRank
public import LatticeCoordinates

/-!
The intrinsic exterior quotient of the integral lattice agrees with
the quotient by the explicit tail relations. Each generator comes
from an actual line, and decomposition on that line proves the converse.
-/

@[expose] public section

noncomputable section
namespace PlaneLines
open PlaneKoszul

variable {p : ℕ} [Fact p.Prime] {X Y L : Type} [AddCommGroup X] [Module (PadicInt p) X]
    [AddCommGroup Y] [Module (PadicInt p) Y]
local notation "R" => PadicInt p

theorem compare_pairs (f : X ≃ₗ[R] Y) (s : L → Submodule R X) (B : Set (⋀[R]^2 Y))
    (h : ∀ l, ∀ x ∈ s l, ∀ y ∈ s l, wed R (f x) (f y) ∈ Submodule.span R B)
    (h' : ∀ z ∈ B, ∃ l, ∃ x ∈ s l, ∃ y ∈ s l, wed R (f x) (f y) = z) :
    (boundaries s).map (square f).toLinearMap = Submodule.span R B := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun l => line_le ?_
    intro x hx y hy
    change square f (wed R x y) ∈ Submodule.span R B
    rw [square_pair]
    exact h l x hx y hy
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨l,x,hx,y,hy,rfl⟩ := h' z hz
  exact ⟨wed R x y,(le_iSup (fun l => line (s l)) l) (contains_pair hx hy),square_pair f _ _⟩

def quotient_pairs (f : X ≃ₗ[R] Y) (s : L → Submodule R X) (B : Set (⋀[R]^2 Y))
    (h : ∀ l, ∀ x ∈ s l, ∀ y ∈ s l, wed R (f x) (f y) ∈ Submodule.span R B)
    (h' : ∀ z ∈ B, ∃ l, ∃ x ∈ s l, ∃ y ∈ s l, wed R (f x) (f y) = z) :
    exteriorQuotient s ≃ₗ[R] ((⋀[R]^2 Y) ⧸ Submodule.span R B) :=
  Submodule.Quotient.equiv _ _ (square f) (compare_pairs f s B h h')

end PlaneLines
end

noncomputable section
namespace PlaneDiagonal
open Module PlaneKoszul PlaneLines IntegralLines
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i)
local notation "D" => PadicInt p
local notation "T" => (PadicInt p ⊗[ℤ] G)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 280000

theorem relation_lift {l : Lines p} {α γ : G} {s : D} (ha : α ∈ U e l)
    (h : e γ = s • e α) :
    ∃ x : V e, x ∈ W e l ∧ coordinates e b hb x = relation b α γ s := by
  have hg : γ ∈ U e l := by
    rw [on_line,h,inc_smul]
    exact l.val.smul_mem _ ((on_line e l _).mp ha)
  let v : T := 1 ⊗ₜ[ℤ] γ - s • (1 ⊗ₜ[ℤ] α)
  have hv : v ∈ V e := by
    rw [LinearMap.mem_ker,map_sub,map_smul,evaluate_pure,evaluate_pure,h,sub_self]
  refine ⟨⟨v,hv⟩,(liftLine e l).range.sub_mem (pure_line e l ⟨γ,hg⟩)
    ((liftLine e l).range.smul_mem s (pure_line e l ⟨α,ha⟩)),?_⟩
  change tail b p v = _
  rw [show v = _ from rfl,map_sub,map_smul,tail_pure,tail_pure,relation]

theorem relators_in :
    ∀ z ∈ relators e b, ∃ l, ∃ x ∈ W e l, ∃ y ∈ W e l,
      wed D (coordinates e b hb x) (coordinates e b hb y) = z := by
  rintro _ ⟨α,γ,η,s,t,ha,hγ,hη,rfl⟩
  let l := generated (e α) ha
  have h : α ∈ U e l := (on_line e l _).mpr (Submodule.mem_span_singleton_self _)
  obtain ⟨x,hx,hx'⟩ := relation_lift e b hb h hγ
  obtain ⟨y,hy,hy'⟩ := relation_lift e b hb h hη
  exact ⟨l,x,hx,y,hy,by rw [hx',hy']⟩

def oneLine (α : G) : Set (I → D) :=
  {v | ∃ (γ : G) (s : D), e γ = s • e α ∧ v = relation b α γ s}

theorem actual_pair (he : Function.Injective e) (l : Lines p) (x : V e) (hx : x ∈ W e l)
    (y : V e) (hy : y ∈ W e l) : wed D (coordinates e b hb x) (coordinates e b hb y)
      ∈ lineSpan e b := by
  by_cases h : ∃ γ : U e l, e γ.val ≠ 0
  · obtain ⟨α,ha,ht⟩ := integral_generator e l h
    let S := Submodule.span D (oneLine e b α.val)
    have hS (v : V e) (hv : v ∈ W e l) : coordinates e b hb v ∈ S := by
      obtain ⟨s,hs,hv'⟩ := decompose_line e l ht (S.comap (tail b p))
        (fun γ t hγ => by
          rw [Submodule.mem_comap,map_sub,map_smul,tail_pure,tail_pure]
          exact Submodule.subset_span (s := oneLine e b α.val) ⟨γ.val,t,hγ,rfl⟩)
        (v := v.val) hv
      have hs' := (smul_eq_zero.mp (hs.symm.trans (show evalPlane e v.val = 0 from
        v.property))).resolve_right ha
      rw [hs',zero_smul,sub_zero] at hv'
      exact hv'
    refine span_pairs ?_ (hS x hx) (hS y hy)
    rintro _ ⟨γ,s,hγ,rfl⟩ _ ⟨γ',t,hγ',rfl⟩
    exact line_mem e b ha hγ hγ'
  push Not at h
  have hz := zero_intersection e l (fun v => he ((h v).trans (map_zero _).symm))
  rw [hz,Submodule.mem_bot] at hy
  rw [hy,map_zero,wed_zero]
  exact Submodule.zero_mem _

def quotient_coords (he : Function.Injective e) :=
  quotient_pairs (X := ↥(V e)) (Y := I → D) (coordinates e b hb) (W e) (relators e b)
    (actual_pair e b hb he) (relators_in e b hb)

end PlaneDiagonal
end
