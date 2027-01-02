module

public import JetWords
public import LineBoundary

/-!
The boundary of any sum of corrected wedges is already in the exterior
image of the one line, over the integral coefficient ring.
-/

@[expose] public section
noncomputable section
namespace KoszulExterior
open PrincipalParts PlaneKoszul Module
open scoped TensorProduct
variable {A E D V W J : Type} [CommRing A] [CommRing E] [CommRing D]
    [Algebra D A] [Algebra A E] [Algebra D E] [IsScalarTower D A E]
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] [Fintype J] [LinearOrder J]
    (x y : A) (μ : E →ₐ[A] A) (n : ℕ)
local notation "Q" => (J → E)
local notation "t" => Pi.basisFun E J

theorem read_square (b : Basis J D W) (F : W →ₗ[D] Q) (hF : ∀ i, F (b i) = t i)
    (j : V →ₗ[D] W) (S : Set Q)
    (hS : ∀ u ∈ S, ∃ a : V, ∀ i, μ (u i) = μ (F (j a) i))
    {w : ⋀[E]^2 Q} (hw : w ∈ square (Submodule.span E S)) :
    readTop x y μ (b.exteriorPower 2) ((t).exteriorPower 2) n w ∈
      (onExterior x y 2 j).range := by
  let M := (onExterior x y 2 j).range
  let N : Submodule E (⋀[E]^2 Q) :=
    { carrier := {v | readTop x y μ (b.exteriorPower 2) ((t).exteriorPower 2) n v ∈ M}
      zero_mem' := by simp
      add_mem' := by
        intro a c ha hc
        simp only [Set.mem_ofPred_eq,map_add]
        exact M.add_mem ha hc
      smul_mem' := by
        intro r v hv
        simp only [Set.mem_ofPred_eq,readTop_scale]
        exact M.smul_mem (μ r) hv }
  suffices square (Submodule.span E S) ≤ N from this hw
  apply SeriesLocal.sq_span
  intro u hu v hv
  obtain ⟨a,ha⟩ := hS u hu
  obtain ⟨c,hc⟩ := hS v hv
  refine ⟨atLevel x y n 1 ⊗ₜ[D] wed D a c,?_⟩
  rw [onExterior_tmul,PlaneLines.map_pair]
  exact (wed_read x y μ n b F hF _ _ _ _ ha hc).symm

end KoszulExterior
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis J ℤ G)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "L" => (PadicInt p ⊗[ℤ] G)
local notation "δ" => SeriesLocal.diff D (letters e)
local notation "d" => form (δ ∘ b)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000

open PrincipalParts KoszulExterior
local notation "F" => Basis.constr (Basis.baseChange D b) D (Pi.basisFun T J)
variable {α : G} {n : ℕ} {l : Lines p}

def embedLine (l : Lines p) : W e l →ₗ[D] L where
  toFun z := z.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem discrepancy_letter (γ α : G) (c : D) (i : J) :
    diag D (F ((1:D) ⊗ₜ[ℤ] γ - c • (1 ⊗ₜ[ℤ] α)) i) =
      (b.repr γ i : A) - C c * (b.repr α i : A) := by
  have hC : diag D (algebraMap D T c) = C c := (fullMap D).commutes (C c)
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,← IsScalarTower.algebraMap_smul T,
    smul_eq_mul,map_sub,map_mul,hC,word_lift,word_lift,map_intCast,map_intCast]

theorem marks_on_line (ha : α ∈ U e l) (v : J → T) (hv : v ∈ jetWords e b α n) :
    ∃ a : W e l, ∀ i : J, fullMap D (v i) =
      fullMap D (F ((embedLine e l) a) i) := by
  obtain ⟨γ,c,he,hv'⟩ := jet_discrepancy e b hv
  have hg : γ ∈ U e l := by
    rw [on_line,he,inc_smul]
    exact l.val.smul_mem _ ((on_line e l _).mp ha)
  refine ⟨⟨discrepancy e he,discrepancy_on_line e he l ha hg⟩,fun i => ?_⟩
  exact (hv' i).trans (discrepancy_letter b γ α c i).symm

local instance (l : Lines p) : AddCommGroup (W e l) :=
  Module.addCommMonoidToAddCommGroup D

theorem jet_square [LinearOrder J] (f h : A) (ha : α ∈ U e l)
    {w : ⋀[T]^2 (J → T)} (hw : w ∈ square (Submodule.span T (jetWords e b α n))) (m : ℕ) :
    readTop f h (fullMap D) ((b.baseChange D).exteriorPower 2)
      ((Pi.basisFun T J).exteriorPower 2) m w ∈
        (onExterior («D»:=D) (V:=↥(W e l)) (W:=(D ⊗[ℤ] G)) f h 2 (embedLine e l)).range :=
  read_square («D»:=D) (V:=↥(W e l)) f h (fullMap D) m (b.baseChange D) (F) (fun i => Basis.constr_basis _ _ _ i)
    (embedLine e l) _ (marks_on_line e b (n:=n) ha) hw


def lineClasses (f h : A) (l : Lines p) :=
  (onExterior («D»:=D) (V:=↥(W e l)) (W:=↥(V e)) f h 2 (W e l).subtype).range

variable [LinearOrder J] {f h : MvPowerSeries Bool (PadicInt p)}

/-- The entire boundary of one of these open classes lies in the single
line summand, before taking any sum over lines or reducing coefficients. -/
theorem delta_single (Y : FullComparison.Coordinates (b.baseChange D) (V e).subtype (d) f h)
    (hg : ∃ r : L →ₗ[D] (V e), r.comp (V e).subtype = LinearMap.id)
    (ha : α ∈ U e l) (m : ℕ) (z : (low (d)).near (fl f) (fl h) 0 m)
    (hz : z.val.2.2 ∈ square (Submodule.span T (jetWords e b α n))) :
    Y.delta ((low (d)).oneAt (fl f) (fl h) 0 m (Submodule.Quotient.mk z)) ∈
      lineClasses e f h l := by
  have he := jet_square e b f h ha hz m
  let v := he.choose
  have hv := he.choose_spec
  have hi := onExterior_inj (V:=↥(V e)) (W:=(D ⊗[ℤ] G)) f h 2 (V e).subtype hg.choose hg.choose_spec
  refine ⟨v,hi ?_⟩
  rw [Y.delta_at,onExterior_comp]
  exact hv

end PlaneDiagonal
end
