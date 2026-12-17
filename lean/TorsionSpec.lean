import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Countable
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
/-!
# Torsion in a tensor product over a group ring

Source: https://mathoverflow.net/questions/300445
Credit: @romechenko
Adaptation: imports narrowed, proposed statement named Target and left unasserted.

The completed group algebra is the inverse limit of the ordinary group algebras
of the open normal quotients. The tensor product in the question is algebraic.
In the tensor product over the coefficient ring, imposing the balance relation
for each group element imposes it for the whole ordinary group algebra. A class
in the resulting quotient is zero exactly when its representative lies in the
submodule of balancing relations.
-/

open scoped TensorProduct

namespace OMA.S_mo_300445

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]

abbrev Stage (U : OpenNormalSubgroup G) :=
  MonoidAlgebra R (G ⧸ U.toSubgroup)

noncomputable def transition {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    Stage R U →ₐ[R] Stage R V :=
  MonoidAlgebra.mapDomainAlgHom R R
    (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) (fun _ hx => h hx))

noncomputable def Completed (G : Type) [Group G] [TopologicalSpace G] :
    Subalgebra R (∀ U : OpenNormalSubgroup G, Stage R U) where
  carrier := {x | ∀ (U V : OpenNormalSubgroup G) (h : U ≤ V), transition R h (x U) = x V}
  zero_mem' := by
    intro U V h
    exact map_zero (transition R h)
  one_mem' := by
    intro U V h
    exact map_one (transition R h)
  add_mem' := by
    intro a b ha hb U V h
    change transition R h (a U + b U) = a V + b V
    rw [map_add, ha U V h, hb U V h]
  mul_mem' := by
    intro a b ha hb U V h
    change transition R h (a U * b U) = a V * b V
    rw [map_mul, ha U V h, hb U V h]
  algebraMap_mem' := by
    intro r U V h
    exact (transition R h).commutes r

noncomputable def groupElement (g : G) : Completed R G :=
  ⟨fun U => MonoidAlgebra.of R (G ⧸ U.toSubgroup) (QuotientGroup.mk' U.toSubgroup g), by
    intro U V h
    simp [transition] <;> rfl⟩

noncomputable def balancedRelations (Γ : Subgroup G) :
    Submodule R (Completed R G ⊗[R] Completed R G) :=
  Submodule.span R {t | ∃ (a b : Completed R G) (γ : Γ),
    t = ((a * groupElement R (γ : G)) ⊗ₜ[R] b) -
        (a ⊗ₜ[R] (groupElement R (γ : G) * b))}

def Target : Prop :=
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
      ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
        ∀ (n : ℕ) (x : Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G),
          0 < n → n • x ∈ balancedRelations (PadicInt p) Γ →
            x ∈ balancedRelations (PadicInt p) Γ

end OMA.S_mo_300445
