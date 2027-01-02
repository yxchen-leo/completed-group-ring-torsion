module

public import FullControl

/-!
At each support level the last generators can be corrected by the
two distinguished ones. Their images on the diagonal are forced by
the logarithmic derivatives, independently of the chosen lifts.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra RingBalance MvPowerSeries SeriesLocal DiagonalRegular
open Support KoszulExterior PrincipalParts Module
variable {B : Type} [CommRing B] {f h : MvPowerSeries Bool B}
local notation "S" => MvPowerSeries Bool B
local notation "T" => Full B
local notation "fl" => lft B (MvPowerSeries Bool B)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024


theorem jet_support (j : Bool) (k : ℕ) (z : T)
    (hz : z ∈ multiples T ((fl f)^k) ((fl h)^k)) :
    jet B j z ∈ multiples S (f^k) (h^k) := by
  obtain ⟨u,v,rfl⟩ := hz
  rw [smul_eq_mul,smul_eq_mul,← map_pow,← map_pow,map_add,jet_mul,jet_mul,
    jet_left,jet_left,mul_zero,mul_zero,add_zero,add_zero,diag_left,diag_left]
  exact ⟨_,_,rfl⟩

variable {G I : Type} [Group G] (χ : G →* MvPowerSeries Bool B)
  (b : Bool ⊕ I → G) (hb : ∀ j, χ (b (.inl j)) = 1 + X j)
local notation "a" => ratio B χ ∘ b

include hb in
theorem jet_correction (H : SupportPair f h) (k : ℕ) (z : T) (hz : fullMap B z = 0) :
    ∃ u v : T, z - (u * a (.inl false) + v * a (.inl true)) ∈
      multiples T ((fl f)^k) ((fl h)^k) ∧
    jet B false z - diag B u ∈ multiples S (f^k) (h^k) ∧
    jet B true z - diag B v ∈ multiples S (f^k) (h^k) := by
  have hm := eliminate_two χ b hb H k z (by rw [hz,map_zero])
  obtain ⟨_,⟨u,v,rfl⟩,t,ht,he⟩ := Submodule.mem_sup.mp hm
  have hw : z - (u * a (.inl false) + v * a (.inl true)) ∈
      multiples T ((fl f)^k) ((fl h)^k) := by
    rw [mul_comm u,mul_comm v,← he,smul_eq_mul,smul_eq_mul,add_sub_cancel_left]
    exact ht
  refine ⟨u,v,hw,?_⟩
  have hh (j : Bool) := jet_support j k _ hw
  simp only [map_sub,map_add,jet_mul,Function.comp_apply,diag_ratio,
    jet_axis _ χ _ _ (hb _),zero_mul,add_zero] at hh
  exact ⟨by simpa using hh false,by simpa using hh true⟩

variable [Fintype I]
local notation "bp" => Pi.basisFun T (Bool ⊕ I)
local notation "rt" => Pi.basisFun T I

def corrected (i : I) (u v : T) : Bool ⊕ I → T :=
  bp (.inr i) - (u • bp (.inl false) + v • bp (.inl true))

theorem corrected_tail (i : I) (u v : T) :
    Axes.tail (corrected i u v) = rt i := by
  classical
  ext j
  simp [Axes.tail,corrected,Pi.basisFun_apply,Pi.single_apply]

theorem full_basis (i : Bool ⊕ I) :
    form a (bp i) = a i := by
  classical
  simp [form,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply]

def jetVector (i : I) : Bool ⊕ I → T :=
  corrected i (fl (jet B false (a (.inr i)))) (fl (jet B true (a (.inr i))))

include hb in
theorem corrected_member (H : SupportPair f h) (k : ℕ) (i : I) :
    ∃ w : Bool ⊕ I → T, Axes.tail w = rt i ∧
      form a w ∈ multiples T ((fl f)^k) ((fl h)^k) ∧
      Congruent f h (fullMap B) k w (jetVector χ b i) := by
  obtain ⟨u,v,hd,hu,hv⟩ := jet_correction χ b hb H k (a (.inr i)) (diag_ratio _ _)
  refine ⟨corrected i u v,corrected_tail _ _ _,?_,?_⟩
  · rw [corrected,map_sub,map_add,map_smul,map_smul,full_basis,full_basis,full_basis]
    exact hd
  intro t
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply zero_of_num
  change diag B (t (corrected i u v)) - diag B (t (jetVector χ b i)) ∈ _
  simp only [jetVector,corrected,map_sub,map_add,map_smul,smul_eq_mul,map_mul,diag_left]
  rw [sub_sub_sub_cancel_left,add_sub_add_comm,← sub_mul,← sub_mul]
  exact Submodule.add_mem _ (from_coeff hu _) (from_coeff hv _)

include hb in
theorem corrected_section (H : SupportPair f h) (k : ℕ) :
    ∃ s : (I → T) →ₗ[T] (Bool ⊕ I → T), Axes.tail.comp s = LinearMap.id ∧
      (∀ z, form a (s z) ∈ multiples T ((fl f)^k) ((fl h)^k)) ∧
      ∀ i, Congruent f h (fullMap B) k (s (rt i)) (jetVector χ b i) := by
  choose w hw hd hu using corrected_member χ b hb H k
  refine ⟨(rt).constr T w,(rt).ext (fun i => ?_),fun z => ?_,fun i => ?_⟩
  · rw [LinearMap.comp_apply,Basis.constr_basis,hw,LinearMap.id_apply]
  · rw [← (rt).sum_repr z,map_sum,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,map_smul,Basis.constr_basis]
    exact Submodule.smul_mem _ _ (hd i)
  rw [Basis.constr_basis]
  exact hu i

end PlaneDiagonal
end
