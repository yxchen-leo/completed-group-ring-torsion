module

public import IntegralLines
public import IntegralRelators

/-!
Deleting the two coordinate entries identifies the kernel of
the completed lattice map with the tail coordinates and computes
its integral rank.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines SeriesLocal
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
local notation "D" => PadicInt p
local notation "T" => (PadicInt p ⊗[ℤ] G)
local notation "B" => b.baseChange (PadicInt p)

def tail (p : ℕ) [Fact p.Prime] : (PadicInt p ⊗[ℤ] G) →ₗ[PadicInt p] (I → PadicInt p) :=
  LinearMap.pi (fun i => (b.baseChange (PadicInt p)).coord (.inr i))

omit [Fintype I] in
theorem tail_entry (x : T) (i : I) : tail b p x i = (B).repr x (.inr i) := rfl

theorem tail_pure (x : G) : tail b p (1 ⊗ₜ[ℤ] x) = tailCoords b p x := by
  funext i
  rw [tail_entry,Basis.baseChange_repr_tmul,tailCoords,coords_apply,zsmul_eq_mul,mul_one]

omit [Fintype I] in
theorem tail_axis (i : Bool) : tail b p ((B) (.inl i)) = 0 := by
  classical
  funext j
  rw [tail_entry,Basis.repr_self,Finsupp.single_apply]
  simp

variable (hb : ∀ i : Bool, e (b (.inl i)) = coordAxis p i)
include hb

omit [Fintype I] in
theorem eval_axis (i : Bool) :
    evalPlane e ((B) (.inl i)) = coordAxis p i := by
  rw [Basis.baseChange_apply,evalPlane,LinearMap.liftBaseChange_tmul,one_smul,hb]

theorem tail_injective :
    Function.Injective ((tail b p).comp (V e).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hs : ∀ i : I, (B).repr x.val (.inr i) = 0 := fun i => congrFun hx i
  have ha := (B).sum_repr x.val
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at ha
  simp only [hs,zero_smul,Finset.sum_const_zero,add_zero] at ha
  have he : evalPlane e x.val = 0 := x.property
  rw [← ha,map_add,map_smul,map_smul,eval_axis e b hb,eval_axis e b hb] at he
  have he₀ := congrArg Prod.fst he
  have he₁ := congrArg Prod.snd he
  simp [coordAxis] at he₀ he₁
  apply Subtype.ext
  rw [← ha,he₀,he₁,zero_smul,zero_smul,add_zero]
  rfl

theorem tail_surjective :
    Function.Surjective ((tail b p).comp (V e).subtype) := by
  classical
  intro y
  let x := ∑ i, y i • (B) (.inr i)
  let v := evalPlane e x
  let z := x - (v.1 • (B) (.inl false) + v.2 • (B) (.inl true))
  have hz : z ∈ V e := by
    rw [LinearMap.mem_ker,map_sub,map_add,map_smul,map_smul,eval_axis e b hb,
      eval_axis e b hb,← build_axes,sub_self]
  refine ⟨⟨z,hz⟩,?_⟩
  change tail b p z = y
  simp only [z,map_sub,map_add,map_smul,tail_axis,smul_zero,add_zero,sub_zero]
  funext i
  rw [tail_entry]
  simp only [x,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,Basis.repr_self]
  simp [Finsupp.single_apply]

def coordinates : (V e) ≃ₗ[D] (I → D) :=
  LinearEquiv.ofBijective ((tail b p).comp (V e).subtype)
    ⟨tail_injective e b hb,tail_surjective e b hb⟩

theorem coordinates_apply (x : V e) : coordinates e b hb x = tail b p x.val := rfl

theorem rank_kernel : finrank D (V e) + 2 = finrank ℤ G := by
  rw [(coordinates e b hb).finrank_eq,finrank_pi,finrank_eq_card_basis b,
    Fintype.card_sum,Fintype.card_bool,add_comm]

end PlaneDiagonal
end
