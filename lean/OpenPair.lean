module

public import DenseAxes
public import CompletedMaps

/-!
A pair of independent directions cuts out an open subgroup. The adjugate
controls its index without requiring either direction to be primitive.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open AllOrders CompletedMaps PlaneAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (x y : PadicInt p × PadicInt p)
local notation "D" => PadicInt p
local notation "U" => (PadicInt p × PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)

def inPair : Plane p →* Plane p :=
  AddMonoidHom.toMultiplicative (twoColumns x y).toAddMonoidHom

theorem pair_continuous : Continuous (inPair x y) := by
  change Continuous (fun v : U => v.1 • x + v.2 • y)
  fun_prop

def adjugate (z : U) : U := (area z y,area x z)

theorem adj_left (z : U) : adjugate x y (twoColumns x y z) = area x y • z := by
  apply Prod.ext <;> simp [adjugate,twoColumns,area] <;> ring

theorem adj_right (z : U) : twoColumns x y (adjugate x y z) = area x y • z := by
  apply Prod.ext <;> simp [adjugate,twoColumns,area] <;> ring

theorem pair_faithful (h : area x y ≠ 0) : Function.Injective (inPair x y) := by
  intro u v hu
  change twoColumns x y u.toAdd = twoColumns x y v.toAdd at hu
  have he := congrArg (adjugate x y) hu
  rw [adj_left,adj_left] at he
  exact Multiplicative.toAdd.injective (smul_right_injective U h he)

theorem pair_open (h : area x y ≠ 0) : IsOpen ((inPair x y).range : Set (Plane p)) := by
  obtain ⟨c,hc⟩ := divides_prime_power h
  let n := (area x y).valuation
  apply Subgroup.isOpen_of_mem_nhds (g:=1)
  apply Filter.mem_of_superset ((grid (p:=p) n).toOpenSubgroup.isOpen.mem_nhds
    (grid (p:=p) n).one_mem)
  intro z hz
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hz.1
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hz.2
  refine ⟨Multiplicative.ofAdd (adjugate x y (c • (r,t))),?_⟩
  apply Multiplicative.toAdd.injective
  change twoColumns x y (adjugate x y (c • (r,t))) = z.toAdd
  rw [adj_right,← mul_smul,mul_comm _ c,hc]
  exact Prod.ext hr.symm ht.symm

theorem pair_equiv (h : area x y ≠ 0) :
    ∃ f : Plane p ≃ₜ* (inPair x y).range, ∀ z, (f z).val = inPair x y z := by
  let u := inPair x y
  let m := MulEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ he => pair_faithful x y h (congrArg Subtype.val he),u.rangeRestrict_surjective⟩
  have ht : Continuous m := (pair_continuous x y).subtype_mk _
  let q := m.toEquiv.toHomeomorphOfContinuousClosed ht ht.isClosedMap
  exact ⟨⟨m,ht,q.symm.continuous⟩,fun _ => rfl⟩

def pushEquivalence {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (R : Type) [CommRing R] (f : G ≃ₜ* H) : C R G ≃ₐ[R] C R H :=
  AlgEquiv.ofAlgHom (push R f.toMulEquiv.toMonoidHom f.continuous)
    (push R f.symm.toMulEquiv.toMonoidHom f.symm.continuous)
    (AlgHom.ext (push_split _ _ _ _ f.apply_symm_apply))
    (AlgHom.ext (push_split _ _ _ _ f.symm_apply_apply))

end PlaneDiagonal
end
