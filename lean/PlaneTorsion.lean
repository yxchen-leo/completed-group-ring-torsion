module

public import PlaneFractions
public import PlaneSupport
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
Torsion commutes with tensoring by principal parts, including the action
of the series ring. A one-step lifting criterion gives all precisions for
the kernel as well as saturation of the image. No separatedness assumption
is made on the target.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion
open AddCommGroup Module TensorProduct PrincipalParts
open scoped TensorProduct

theorem mem {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (x : M) :
    x ∈ tor A M ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
  (mem_torsion x).trans isOfFinAddOrder_iff_nsmul_eq_zero

section Arrays
variable {B V U : Type} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup U] [Module B U]
local notation "S" => MvPowerSeries Bool B
local notation "H₀" => PrincipalParts.Plane B
local notation "N" => ℕ × ℕ

def array : H₀ ⊗[B] V ≃ₗ[B] N →₀ V :=
  (TensorProduct.congr expansion (LinearEquiv.refl B V)).trans
    (finsuppScalarLeft B V N)

theorem array_tmul (z : H₀) (v : V) (j : N) :
    array (z ⊗ₜ[B] v) j = expansion z j • v := by
  rw [array,LinearEquiv.trans_apply,congr_tmul,LinearEquiv.refl_apply,
    finsuppScalarLeft_apply_tmul_apply]

theorem push_tmul (g : V →ₗ[B] U) (z : H₀) (v : V) :
    push g (z ⊗ₜ[B] v) = z ⊗ₜ[B] g v := by
  rw [push,AlgebraTensorModule.map_tmul,LinearMap.id_apply]

theorem natural (g : V →ₗ[B] U) (z : H₀ ⊗[B] V) (j : N) :
    array (push g z) j = g (array z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul h v => rw [push_tmul,array_tmul,array_tmul,map_smul]
  | add a b ha hb => rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,ha,hb,map_add]

theorem push_onto {g : V →ₗ[B] U} (hg : Function.Surjective g) :
    Function.Surjective (push g) :=
  TensorProduct.map_surjective (g := LinearMap.id (M:=H₀) (R:=B)) Function.surjective_id hg

theorem push_injective {g : V →ₗ[B] U} (hg : Function.Injective g) :
    Function.Injective (push g) := by
  intro x y h
  apply array.injective
  ext i
  apply hg
  rw [← natural,← natural,h]

theorem in_range (C : Submodule B V) (z : H₀ ⊗[B] V) :
    z ∈ (push C.subtype).range ↔ ∀ j, array z j ∈ C := by
  constructor
  · rintro ⟨x,rfl⟩ j
    rw [natural]
    exact (array x j).property
  intro h
  let w : N →₀ C := Finsupp.onFinset (array z).support
    (fun i => ⟨array z i,h i⟩) (by
      intro i hi
      exact Finsupp.mem_support_iff.mpr (fun e => hi (Subtype.ext e)))
  refine ⟨array.symm w,array.injective ?_⟩
  ext i
  rw [natural,LinearEquiv.apply_symm_apply]
  rfl

theorem right_exact (C : Submodule B V) :
    (push C.mkQ).ker = (push C.subtype).range := by
  ext z
  rw [in_range,LinearMap.mem_ker,← array.injective.eq_iff,map_zero,Finsupp.ext_iff]
  exact forall_congr' (fun j => by rw [natural,Finsupp.zero_apply]; exact Submodule.Quotient.mk_eq_zero _)

theorem full_torsion (w : H₀ ⊗[B] tor B V) : w ∈ tor S (H₀ ⊗[B] tor B V) := by
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | tmul a v =>
    obtain ⟨n,hn,he⟩ := (mem v.val).mp v.property
    have h : n • v = 0 := Subtype.ext he
    exact (mem _).mpr ⟨n,hn,by rw [← Nat.cast_smul_eq_nsmul B,← tmul_smul,Nat.cast_smul_eq_nsmul,h,tmul_zero]⟩

theorem tor_range : (push (tor B V).subtype).range = tor S (H₀ ⊗[B] V) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn,he⟩ := (mem _).mp (full_torsion x)
    exact (mem _).mpr ⟨n,hn,by rw [← map_nsmul,he,map_zero]⟩
  intro z hz
  obtain ⟨n,hn,he⟩ := (mem _).mp hz
  rw [in_range]
  intro j
  apply (mem _).mpr
  exact ⟨n,hn,by rw [← Finsupp.smul_apply,← map_nsmul,he,map_zero,Finsupp.zero_apply]⟩

def tor_equiv : H₀ ⊗[B] tor B V ≃ₗ[S] tor S (H₀ ⊗[B] V) :=
  (LinearEquiv.ofInjective _ (push_injective (tor B V).subtype_injective)).trans
    (LinearEquiv.ofEq _ _ tor_range)

omit [Module B U] in
theorem push_kernel [Module S U] (ψ : H₀ ⊗[B] V →ₗ[S] U) (C : Submodule B V)
    (h : ∀ z v, v ∈ C → ψ (z ⊗ₜ[B] v) = 0) :
    (push C.mkQ).ker ≤ ψ.ker := by
  rw [right_exact]
  rintro _ ⟨w,rfl⟩
  rw [LinearMap.mem_ker]
  induction w using TensorProduct.inductionOn with
  | tmul z v => rw [push_tmul]; exact h z v v.property
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,zero_add]

end Arrays

section Algebraic
variable {A F U M : Type} [CommRing A] [AddCommGroup F] [Module A F]
  [AddCommGroup U] [Module A U] [AddCommGroup M] [Module A M]
  (q : F →ₗ[A] U) (ψ : F →ₗ[A] M) (p : ℕ)

/-- A one-step lifting criterion. The representative after division has
to map to the prescribed element, even in the presence of p-torsion. -/
def Division : Prop := ∀ x t, ψ x = p • t → ∃ y, ψ y = t ∧ q x = p • q y

theorem divisible (h : Division q ψ p) (x) (hx : ψ x = 0) (a : ℕ) :
    ∃ y, ψ y = 0 ∧ q x = (p^a : ℕ) • q y := by
  induction a generalizing x with
  | zero => exact ⟨x,hx,by simp⟩
  | succ a ih =>
    obtain ⟨y,hy,he⟩ := h x 0 (by rw [hx,smul_zero])
    obtain ⟨z,hz,ht⟩ := ih y hy
    exact ⟨z,hz,by rw [he,ht,pow_succ',mul_smul]⟩

theorem saturated (h : Division q ψ p) :
    Function.Injective (fun t : M ⧸ ψ.range => p • t) := by
  intro s t he
  obtain ⟨a,rfl⟩ := ψ.range.mkQ_surjective s
  obtain ⟨b,rfl⟩ := ψ.range.mkQ_surjective t
  rw [← sub_eq_zero,← smul_sub,← map_sub,← map_nsmul] at he
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  obtain ⟨y,hy,_⟩ := h _ _ hx
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,hy⟩

theorem identify (hq : Function.Surjective q) (hker : q.ker = ψ.ker)
    (ht : tor A M ≤ ψ.range) :
    Nonempty (tor A U ≃ₗ[A] tor A M) := by
  let f := q.liftOfSurjective hq ⟨ψ,hker.le⟩
  have hf (x) : f (q x) = ψ x := LinearMap.equivOfSurjective_apply hq hker.le
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := hq z
    rw [hf] at hz
    apply LinearMap.mem_ker.mp
    rw [hker]
    exact hz
  have hmem (u) : f u ∈ tor A M ↔ u ∈ tor A U := by
    rw [mem,mem]
    simp only [← map_nsmul,map_eq_zero_iff f hi]
  let g : tor A U →ₗ[A] tor A M :=
    (f.comp (tor A U).subtype).codRestrict _ fun z => (hmem _).mpr z.property
  refine ⟨LinearEquiv.ofBijective g ⟨?_,?_⟩⟩
  · exact fun a b he => Subtype.ext (hi (congrArg Subtype.val he))
  intro v
  obtain ⟨x,hx⟩ := ht v.property
  have he := (hf x).trans hx
  exact ⟨⟨q x,(hmem _).mp (he.symm ▸ v.property)⟩,Subtype.ext he⟩
end Algebraic

section Recovery
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 52000
set_option maxHeartbeats 800000
variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "S" => MvPowerSeries Bool D
local notation "H₀" => PrincipalParts.Plane D
variable {V M : Type} [AddCommGroup V] [Module (PadicInt p) V]
  [Module.Finite (PadicInt p) V] [AddCommGroup M] [Module (MvPowerSeries Bool (PadicInt p)) M]
  [Module (PadicInt p) M] [IsScalarTower (PadicInt p) (MvPowerSeries Bool (PadicInt p)) M]
  (C : Submodule (PadicInt p) V) (ψ : PrincipalParts.Plane (PadicInt p) ⊗[PadicInt p] V →ₗ[MvPowerSeries Bool (PadicInt p)] M)

theorem comparison (kill : ∀ (z : H₀) (v : V), v ∈ C → ψ (z ⊗ₜ[D] v) = 0)
    (lift : Division (push C.mkQ) ψ p) :
    Nonempty ((H₀ ⊗[D] tor D (V ⧸ C)) ≃ₗ[S] tor S M) := by
  have hk : (push C.mkQ).ker = ψ.ker := by
    refine le_antisymm (push_kernel ψ C kill) ?_
    intro x hx
    rw [LinearMap.mem_ker]
    apply array.injective
    rw [map_zero]
    ext j
    rw [Finsupp.zero_apply]
    apply PlaneSupport.separated (p:=p)
    intro a _
    obtain ⟨y,_,hy⟩ := divisible _ _ _ lift x hx a
    exact ⟨array (push C.mkQ y) j,by rw [hy,map_nsmul,Finsupp.smul_apply]⟩
  have ht : tor S M ≤ ψ.range := by
    intro x hx
    obtain ⟨n,hn,he⟩ := (mem x).mp hx
    apply (Submodule.Quotient.mk_eq_zero ψ.range).mp
    apply PlaneSupport.no_torsion (p:=p) (saturated _ _ _ lift)
    exact (mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n,hn,by change n • ψ.range.mkQ x = 0; rw [← map_nsmul,he,map_zero]⟩)
  obtain ⟨e⟩ := identify _ ψ (push_onto C.mkQ_surjective) hk ht
  exact ⟨tor_equiv.trans e⟩

end Recovery
end PlaneTorsion
end
