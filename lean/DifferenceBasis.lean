module

public import SingleLineImage

/-!
The vectors Eγ − c Eα form an integral basis of the actual line kernel
for any line basis with the specified divisibilities.
-/

@[expose] public section
noncomputable section
namespace IntegralLines
open Module

variable {R Y L Z V J : Type} [CommRing R] [IsDomain R]
  [AddCommGroup Y] [Module R Y] [AddCommGroup L] [Module R L] [AddCommGroup Z] [Module R Z]
  [IsTorsionFree R Z] [AddCommGroup V] [Module R V] [Fintype J]
  (b : Basis (Option J) R Y) (f : Y →ₗ[R] L) (g : L →ₗ[R] Z)
  (i : V →ₗ[R] L) (s : J → R) (v : J → V)
  (hi : Function.Injective i) (hf : Function.Injective f)
  (he : ∀ j, i (v j) = f (b (some j)) - s j • f (b none))

include he hf in
omit [IsDomain R] in
theorem difference_independent : LinearIndependent R v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h : ∑ t, c t • (b (some t) - s t • b none) = 0 := by
    apply hf
    rw [map_sum,map_zero]
    simp only [map_smul,map_sub,← he]
    simp only [← i.map_smul,← map_sum,hc,map_zero]
  have ht := congrArg (b.coord (some j)) h
  simp only [map_sum,map_smul,map_sub,map_zero,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply] at ht
  simpa [ite_smul] using ht

include he hi in
omit [Fintype J] in
theorem difference_span (hg : g (f (b none)) ≠ 0)
    (hz : ∀ x, g (i x) = 0) (hr : ∀ x, ∃ y, f y = i x) :
    ⊤ ≤ Submodule.span R (Set.range v) := by
  let N := Submodule.span R (Set.range v)
  have h (y : Y) : ∃ x ∈ N, ∃ t : R, f y = i x + t • f (b none) := by
    have hy : y ∈ Submodule.span R (Set.range b) := by rw [b.span_eq];trivial
    induction hy using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨(_|j),rfl⟩ := hu
      · exact ⟨0,N.zero_mem,1,by simp⟩
      · exact ⟨_,Submodule.subset_span ⟨j,rfl⟩,s j,by rw [he,sub_add_cancel]⟩
    | zero => exact ⟨0,N.zero_mem,0,by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨u,hu,a,ha⟩ := ha
      obtain ⟨w,hw,c,hc⟩ := hb
      exact ⟨_,N.add_mem hu hw,a+c,by rw [map_add,ha,hc,map_add,add_smul,add_add_add_comm]⟩
    | smul r _ _ ha =>
      obtain ⟨u,hu,a,ha⟩ := ha
      exact ⟨_,N.smul_mem r hu,r*a,by rw [map_smul,ha,smul_add,map_smul,mul_smul]⟩
  intro x _
  obtain ⟨y,hy⟩ := hr x
  obtain ⟨w,hw,t,ht⟩ := h y
  rw [hy] at ht
  have he' := congrArg g ht
  rw [hz,map_add,hz,map_smul,zero_add] at he'
  have h₀ := (smul_eq_zero.mp he'.symm).resolve_right hg
  rw [h₀,zero_smul,add_zero] at ht
  exact (hi ht).symm ▸ hw

end IntegralLines
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (l : Lines p)
  (c : Basis (Option J) ℤ (U e l)) (s : J → PadicInt p)
  (hs : ∀ j, e (c (some j)).val = s j • e (c none).val)
local notation "D" => PadicInt p
local instance (l : Lines p) : AddCommGroup (W e l) :=
  Module.addCommMonoidToAddCommGroup D

def lineVector (j : J) : W e l :=
  ⟨discrepancy e (hs j),discrepancy_on_line e (hs j) l (c none).property (c (some j)).property⟩

omit [Fintype J] in
theorem difference_value (j : J) :
    embedLine e l (lineVector e l c s hs j) = liftLine e l ((c.baseChange D) (some j)) -
      s j • liftLine e l ((c.baseChange D) none) := by
  rw [Basis.baseChange_apply,Basis.baseChange_apply,liftLine,
    LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
  rfl

variable [Module.Finite ℤ G]
theorem difference_basis (h : e (c none).val ≠ 0) :
    ∃ b : Basis J D (W e l), ∀ j, b j = lineVector e l c s hs j := by
  have h₁ := difference_independent (c.baseChange D) (liftLine e l) (embedLine e l) s
    (lineVector e l c s hs) (lift_injective e l) (difference_value e l c s hs)
  have hi : Function.Injective (embedLine e l) := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hg : evalPlane e (liftLine e l ((c.baseChange D) none)) ≠ 0 := by
    rw [Basis.baseChange_apply,liftLine,LinearMap.baseChange_tmul,Submodule.subtype_apply,
      evaluate_pure]
    exact h
  have h₂ := difference_span (c.baseChange D) (liftLine e l) (evalPlane e) (embedLine e l)
    s (lineVector e l c s hs) hi (difference_value e l c s hs) hg
    (fun v => v.val.property) (fun v => v.property)
  exact ⟨Basis.mk h₁ h₂,fun j => Basis.mk_apply _ _ j⟩

end PlaneDiagonal
end
