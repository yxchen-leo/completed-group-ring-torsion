module

public import AxisLines
public import NoOtherLines

/-!
Compute both integral intersections inside the actual kernel, in the
coordinates obtained by deleting the two primitive generators. Neither
the axis spaces nor their generators are assumptions.
-/

@[expose] public section

noncomputable section
namespace AxisWedges
open Module
variable {p n : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "F" => (Fin n → D)
local notation "P" => ((Fin n → D) × (Fin n → D))

theorem sum_axes (x : F) : ∑ i, x i • U p i = (x,0) := by
  apply Prod.ext <;> funext j <;> simp [U,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem sum_vertical (a : Fin n → ℕ) (x : F) :
    ∑ i, -x i • ((p : D)^(a i) • Z p i - U p i) =
      (x,fun i => -((p : D)^(a i) * x i)) := by
  apply Prod.ext <;> funext j <;>
    simp [U,Z,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_comm]

theorem in_horizontal (x : P) (h : x.2 = 0) : x ∈ axisH p := by
  rw [show x = (x.1,0) by rw [← h],← sum_axes]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

theorem in_vertical (a : Fin n → ℕ) (x : P)
    (h : ∀ i, (p : D)^(a i) * x.1 i + x.2 i = 0) : x ∈ axisV p a := by
  have he : x = (x.1,fun i => -((p : D)^(a i) * x.1 i)) :=
    Prod.ext rfl (funext fun i => eq_neg_of_add_eq_zero_right (h i))
  rw [he,← sum_vertical]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

end AxisWedges
end

noncomputable section
namespace PowerPlane
open Module IntegralLines PlaneDiagonal SeriesLocal
open scoped TensorProduct

variable {p n : ℕ} [hp : Fact p.Prime] (t : PadicInt p) (a : Fin n → ℕ)
local notation "D" => PadicInt p
local notation "P" => ((Fin n → D) × (Fin n → D))
local notation "e" => embed t a
local notation "b" => basis n

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 260000

def split (p n : ℕ) [Fact p.Prime] :=
  LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) (PadicInt p) (PadicInt p)

def columns : (V e) ≃ₗ[D] P := (coordinates e b (axes t a)).trans (split p n)

def projected (l : Lines p) : Submodule D P :=
  (W e l).map (columns t a).toLinearMap

theorem on_tail (x : Word n) (i : Tail n) :
    tailCoords b p x i = x (.inr i) := by
  rw [tailCoords,coords_apply,basis,Pi.basisFun_repr]

theorem axis_tail (i : Bool) : tailCoords b p (b (.inl i)) = 0 := by
  funext j
  simp [on_tail,basis_entry]

theorem project_le (l : Lines p) (S : Submodule D P)
    (h : ∀ x ∈ U e l, split p n (tailCoords b p x) ∈ S) :
    projected t a l ≤ S := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, liftLine e l y = x.val := hx
  change split p n (tail b p x.val) ∈ S
  rw [← hy]
  clear hy
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add]
    exact S.add_mem hx hy
  | tmul c z =>
    rw [show c ⊗ₜ[ℤ] z = c • (1 ⊗ₜ[ℤ] z) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul]
    apply S.smul_mem
    rw [liftLine,LinearMap.baseChange_tmul,tail_pure]
    exact h _ z.property

theorem project_mem {l : Lines p} {i : Bool} {γ : Word n} {z : D}
    (h : b (.inl i) ∈ U e l) (hg : e γ = z • e (b (.inl i))) :
    split p n (tailCoords b p γ) ∈ projected t a l := by
  obtain ⟨x,hx,he⟩ := relation_lift e b (axes t a) h hg
  rw [relation,axis_tail,smul_zero,sub_zero] at he
  exact ⟨x,hx,congrArg (split p n) he⟩

theorem project_horizontal (h : Independent t n) :
    projected t a (horizontalAxis p) = AxisWedges.axisH p := by
  apply le_antisymm
  · refine project_le t a _ _ (fun x hx => AxisWedges.in_horizontal _ ?_)
    rw [horizontal_iff,second_zero t a h] at hx
    funext j
    change tailCoords b p x (.inr j) = 0
    rw [on_tail,← s_succ x j,hx,Pi.zero_apply,Int.cast_zero]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have he : split p n (tailCoords b p (b (.inr (.inl i)))) = AxisWedges.U p i := by
    apply Prod.ext <;> funext j <;> simp [split,on_tail,basis_entry,AxisWedges.U,Pi.single_apply]
  rw [← he]
  refine project_mem t a (i := false) (z := (p : D)^(a i) * A t n i.succ) ?_ ?_
  · rw [horizontal_iff,axes]; rfl
  rw [u_image,axes]
  simp [coordAxis,Prod.smul_mk]

def verticalWord (p : ℕ) (i : Fin n) : Word n :=
  (p : ℤ)^(a i) • b (.inr (.inr i)) - b (.inr (.inl i))

theorem v_image (i : Fin n) :
    embed t a (verticalWord a p i) = (0,(p : D)^(a i) * B t n i.succ) := by
  rw [verticalWord,map_sub,map_zsmul,w_image,u_image]
  apply Prod.ext <;> simp [zsmul_eq_mul]

theorem v_tail (i : Fin n) :
    split p n (tailCoords b p (verticalWord a p i)) =
      (p : D)^(a i) • AxisWedges.Z p i - AxisWedges.U p i := by
  apply Prod.ext <;> funext j <;>
    simp [split,on_tail,verticalWord,basis_entry,AxisWedges.U,AxisWedges.Z,Pi.single_apply]

theorem project_vertical (h : Independent t n) :
    projected t a (verticalAxis p) = AxisWedges.axisV p a := by
  apply le_antisymm
  · refine project_le t a _ _ (fun x hx => AxisWedges.in_vertical a _ ?_)
    rw [vertical_iff,first_zero t a h] at hx
    intro i
    change (p : D)^(a i) * tailCoords b p x (.inl i) + tailCoords b p x (.inr i) = 0
    rw [on_tail,on_tail]
    have he := congrFun hx i.succ
    rw [r_succ,Pi.zero_apply] at he
    exact_mod_cast he
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  change (p : D)^(a i) • AxisWedges.Z p i - AxisWedges.U p i ∈ projected t a _
  rw [← v_tail (p := p) a i]
  refine project_mem t a (i := true) (z := (p : D)^(a i) * B t n i.succ) ?_ ?_
  · rw [vertical_iff,axes]; rfl
  rw [v_image,axes]
  simp [coordAxis,Prod.smul_mk]

end PowerPlane
end
