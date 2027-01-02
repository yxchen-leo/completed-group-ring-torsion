module

public import PlaneComparison
public import PlaneTorsion
public import OverlapLift

/-!
The supported comparison from local algebra on two charts.
Realized is a finite-rectangle test for integral line classes. Charts
is a generation statement for syzygies modulo p, and GenericTwo is an
annihilator test in degree two. This theorem reduces all higher precision
lifting to these inputs with no hypothesis on separatedness of the tensor.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra PrincipalParts PlaneTensor PlaneTorsion Support PlaneKoszul
open scoped TensorProduct

section Clearing
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) {x y : R}

theorem clear_line {f : R} (hf : f ∈ multiples R x y)
    {z : P} (hz : K.d z = 0) {w : L} (hw : K.b w = f • z) :
    ∃ u v, K.Cycle x y 0 u v w := by
  obtain ⟨a,b,rfl⟩ := hf
  refine ⟨-(b • z),a • z,?_⟩
  simp only [Low.Cycle,hw,map_neg,map_smul,hz,smul_zero,neg_zero,true_and]
  module

theorem adjust {t t' : T} {u v : P} {w : L} (h : K.Cycle x y t u v w)
    (he : K.d.range.mkQ t = K.d.range.mkQ t') :
    ∃ u' v', K.Cycle x y t' u' v' w := by
  rw [← sub_eq_zero,← map_sub] at he
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero K.d.range).mp he
  refine ⟨u - x • a,v - y • a,?_,?_,?_⟩
  · rw [map_sub,map_smul,h.1,ha,smul_sub,sub_sub_cancel]
  · rw [map_sub,map_smul,h.2.1,ha,smul_sub,sub_sub_cancel]
  rw [h.2.2]
  module

end Clearing

variable {B I : Type} [CommRing B] [Fintype I] [LinearOrder I]
local notation "S" => MvPowerSeries Bool B
local notation "X₁" => (X false : S)
local notation "X₂" => (X true : S)
local notation "E" => Both Bool B
local notation "l" => first B Bool
local notation "W" => ⋀[B]^2 (I → B)
local notation "L" => ⋀[E]^2 (I → E)
local notation "F" => PrincipalParts.Plane B ⊗[B] W

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 82000
set_option maxHeartbeats 940000

theorem symbol_scale (n : ℕ) (t : E) (w : L) :
    symbol n (t • w) = mu t • symbol n w :=
  readTop_scale X₁ X₂ diagonalMap ((Pi.basisFun B I).exteriorPower 2)
    ((Pi.basisFun E I).exteriorPower 2) n t w

variable (C : Submodule B (⋀[B]^2 (I → B)))

def marked : Submodule E L where
  carrier := {w | ∀ n, push C.mkQ (symbol n w) = 0}
  zero_mem' := fun _ => by rw [map_zero,map_zero]
  add_mem' hu hv n := by rw [map_add,map_add,hu n,hv n,zero_add]
  smul_mem' t w hw n := by rw [symbol_scale,map_smul,hw n,smul_zero]

theorem mark_lift {v : W} (hv : v ∈ C) : exterior («E»:=Both Bool B) v ∈ marked C := by
  intro n
  rw [symbol_lift,push_tmul,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero C).mpr hv,
    TensorProduct.tmul_zero]

variable [IsNoetherianRing B] {d : (I → Both Bool B) →ₗ[Both Bool B] Both Bool B}
    (hd : ∀ u, mu (d u) = 0)
local notation "x₀" => l X₁
local notation "y₀" => l X₂

omit [IsNoetherianRing B] in
include hd in
theorem read_error (n : ℕ) {w : L}
    (hw : w ∈ marked C ⊔ (low d).thickBound (x₀^n) (y₀^n)) :
    push C.mkQ (symbol n w) = 0 := by
  rcases Submodule.mem_sup.mp hw with ⟨a,ha,b,hb,rfl⟩
  rw [thin (thin_d hd n n)] at hb
  rw [map_add,(symbol_kernel n b).mpr hb,add_zero]
  exact ha n

theorem div_step [IsAddTorsionFree B] {m : ℕ} (hm : m ≠ 0)
    (hc : (low d).Charts x₀ y₀ (m:E) (marked C))
    (hg : (low d).GenericTwo x₀ y₀ (m:E)) :
    Division (push C.mkQ) (psi hd) m := by
  let := flat_both B Bool
  intro a z h
  obtain ⟨t,rfl⟩ := d.range.mkQ_surjective z
  obtain ⟨n,r,u,v,w,hz,rfl⟩ := represented hd a
  rw [psi_value hd n hz,← map_nsmul,← Nat.cast_smul_eq_nsmul E] at h
  obtain ⟨s,t',hs⟩ := adjust (low d) hz h
  have h₀ : IsSMulRegular E (m:E) :=
    (map_natCast l m) ▸ (scalar_regular B Bool m hm).of_flat («S»:=Both Bool B)
  have h₁ : IsSMulRegular (I → E) (m:E) :=
    fun {_ _} he => funext (fun i => h₀ (congrFun he i))
  obtain ⟨k,u',v',w',hz',he⟩ := (low d).divide x₀ y₀ _ (marked C) hc hg h₀ h₁ n hs
  refine ⟨symbol (n+k) w',psi_value hd _ hz',?_⟩
  have hh := read_error C hd (n+k) he
  rw [map_sub,symbol_scale,symbol_scale,map_pow,map_mul,mu_left,mu_left,map_natCast,
    Nat.cast_smul_eq_nsmul,← map_smul,symbol_enlarge,map_sub,map_nsmul,sub_eq_zero] at hh
  exact hh

/-- Integral line representatives approximate the specified exterior vector
at each rectangle, with a differential divisible by an element of its ideal. -/
def Realized (d : (I → E) →ₗ[E] E) (v : W) : Prop :=
  ∀ n : ℕ, ∃ (w : L) (z : I → E) (f : E),
    w - exterior v ∈ multiples L (x₀^n) (y₀^n) ∧
    f ∈ multiples E (x₀^n) (y₀^n) ∧ d z = 0 ∧ differential d w = f • z

theorem zero_realized {v : W} (hv : Realized d v) (n : ℕ) :
    evalBox hd n (exterior v) = 0 := by
  obtain ⟨w,z,f,hw,hf,hz,he⟩ := hv n
  have h₁ := on_box hd n hw
  rw [map_sub,sub_eq_zero] at h₁
  rw [← h₁,← psi_symbol hd n w,psi_zero]
  exact clear_line (low d) hf hz he

theorem annihilate (hc : C ≤ Submodule.span B {v | Realized d v})
    (a : PrincipalParts.Plane B) (v : W) (hv : v ∈ C) :
    psi hd (a ⊗ₜ[B] v) = 0 := by
  obtain ⟨n,s,rfl⟩ := represent X₁ X₂ a
  have ht : Submodule.span B {v | Realized d v} ≤ (level hd n).ker :=
    Submodule.span_le.mpr (fun _ h => zero_realized hd h n)
  have he : evalBox hd n (exterior v) = 0 := ht (hc hv)
  rw [psi_at,he,smul_zero]

end PlaneDiagonal

namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra PlaneTorsion PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I] [LinearOrder I]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool D
local notation "E" => Both Bool D
local notation "W" => ⋀[D]^2 (I → D)
local notation "x₀" => first D Bool (X false)
local notation "y₀" => first D Bool (X true)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 82000
set_option maxHeartbeats 940000

theorem from_charts {d : (I → E) →ₗ[E] E} (hd : ∀ u, mu (d u) = 0)
    (C : Submodule D W) (hC : C ≤ Submodule.span D {v | Realized d v})
    (hc : (low d).Charts x₀ y₀ (p:E) (marked C))
    (hg : (low d).GenericTwo x₀ y₀ (p:E)) :
    Nonempty ((PrincipalParts.Plane D ⊗[D] tor D (W ⧸ C)) ≃ₗ[A] tor A (E ⧸ d.range)) :=
  PlaneTorsion.comparison C (psi hd) (annihilate C hd hC) (div_step C hd hp.out.ne_zero hc hg)
end PlaneDiagonal
end
