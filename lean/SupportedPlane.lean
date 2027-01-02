module

public import ExactSupport
public import BoundaryIdentification
public import PuncturedComparison

/-!
The general supported homology calculation in two chosen coordinates.
The canonical map, its kernel, and the torsion-free cokernel are
specified before extracting the torsion isomorphism.
-/

@[expose] public section

noncomputable section
namespace PlaneLines
open PlaneKoszul PlaneTorsion
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {X Y L J : Type} [AddCommGroup X] [Module (PadicInt p) X]
    [AddCommGroup Y] [Module (PadicInt p) Y]
local notation "R" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "H" => PrincipalParts.Plane (PadicInt p)

variable {M N : Type} [AddCommGroup M] [Module (MvPowerSeries Bool (PadicInt p)) M]
    [AddCommGroup N] [Module (MvPowerSeries Bool (PadicInt p)) N]

theorem from_pairs (f : X ≃ₗ[R] Y) (s : L → Submodule R X) (B : Set (⋀[R]^2 Y))
    (h : ∀ l, ∀ x ∈ s l, ∀ y ∈ s l, wed R (f x) (f y) ∈ Submodule.span R B)
    (h' : ∀ z ∈ B, ∃ l, ∃ x ∈ s l, ∃ y ∈ s l, wed R (f x) (f y) = z)
    (hc : Supported (Submodule.span R B) M) : Sequence s M :=
  hc.transfer (square f) (compare_pairs f s B h h') (LinearEquiv.refl A M)

theorem Sequence.move {s : L → Submodule R X} (h : Sequence s M)
    (g : M ≃ₗ[A] N) : Sequence s N :=
  Supported.transfer (C := boundaries s) (T := boundaries s) (M := M) h (LinearEquiv.refl R _)
    (by simp) g

theorem Sequence.torsion {s : L → Submodule R X} (h : Sequence s M) :
    Nonempty ((H ⊗[R] tor R (exteriorQuotient s)) ≃ₗ[A] tor A M) :=
  Supported.torsion (C := boundaries s) h

end PlaneLines
end

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module PlaneAlgebra PlaneTorsion SeriesLocal IntegralLines DiagonalRegular
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  [Fintype I] [LinearOrder I]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "E" => Both Bool (PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b))

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 200000

omit [LinearOrder I] in
theorem tail_diagonal (z : I → E) : mu (d z) = 0 := by
  rw [tail_system]
  exact diagonal_system _ _ _

theorem exact_comparison (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) :
    ExactSupport (lineSpan e b) (psi (tail_diagonal e b)) := by
  let : Free ℤ G := Free.of_basis b
  let : Module.Finite ℤ G := Module.Finite.of_basis b
  have ha := axes_letters e b hb
  have hi := independent_chars e he b
  refine exact_support _ _ (annihilate _ _ (all_realized ha))
    (div_step _ _ hp.out.ne_zero ?_ (overlap p (letters e) b ha hi))
  refine chart_criterion p (letters e) v ha _ hi ?_
  intro P _ hs ht
  exact along_graph ha hi P (line_if_identified e he hs
    (fun h => ht (geometry e b he hb _ hs h)))

omit [LinearOrder I] in
theorem via_support {N : Type} [AddCommGroup N] [Module A N] (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) (h : Supported (lineSpan e b) N) :
    PlaneSupported e N := by
  have h' := PlaneLines.from_pairs (p := p) (L := Lines p) (M := N) (X := ↥(V e)) (Y := I → D)
    (coordinates e b hb) (W e) (relators e b) (actual_pair e b hb he) (relators_in e b hb) h
  exact h'

theorem actual_support (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) :
    PlaneSupported e (E ⧸ (d).range) := by
  have h := via_support e b (N := E ⧸ (d).range) he hb
    ⟨psi (tail_diagonal e b),exact_comparison e b he hb⟩
  exact h

theorem model_support (he : Function.Injective e)
    (hb : ∀ i, e (b (.inl i)) = coordAxis p i) :
    PlaneSupported e (Model (letters e) (Set.range ((v) ∘ Sum.inr))) := by
  have h := actual_support e b he hb
  rw [tail_system,system_range] at h
  exact h

end PlaneDiagonal
end
