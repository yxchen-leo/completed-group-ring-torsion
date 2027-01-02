module

public import PlaneRecovery
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Integral line lattices for an arbitrary embedded finite free abelian group
The underlying lattice and line submodules are defined in PlaneObjects.
-/

@[expose] public section

namespace IntegralLines
open LinearMap Module TensorProduct PlaneLines
open scoped TensorProduct
noncomputable section

theorem split_kernel {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Finite R M] [Module.IsTorsionFree R N] (f : M →ₗ[R] N) :
    ∃ r : M →ₗ[R] f.ker, r.comp f.ker.subtype = LinearMap.id := by
  have : Module.Free R f.range := Module.free_of_finite_type_torsion_free'
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let a := LinearMap.id - u.comp f.rangeRestrict
  have ha (x : M) : a x ∈ f.ker := by
    apply mem_ker.mpr
    change f (x - u (f.rangeRestrict x)) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hu (f.rangeRestrict x))).symm
  refine ⟨a.codRestrict _ ha, LinearMap.ext fun x => Subtype.ext ?_⟩
  have hz : f.rangeRestrict x.val = 0 := Subtype.ext x.property
  change x.val - u (f.rangeRestrict x.val) = x.val
  rw [hz,map_zero,sub_zero]

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => ℤ_[p]
local notation "K" => ℚ_[p]

variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
variable (u : M →ₗ[ℤ] (ℤ_[p] × ℤ_[p])) (l : Lines p)

theorem split_W :
    ∃ r : (V u) →ₗ[D] (W u l), r.comp (W u l).subtype = LinearMap.id := by
  have : Module.IsTorsionFree ℤ ((K × K) ⧸ l.val) := Module.IsTorsionFree.trans K
  obtain ⟨r,hr⟩ := split_kernel (quotientLine u l)
  let j := liftLine u l
  let t := r.baseChange D
  have ht : t.comp j = LinearMap.id := by
    rw [show t.comp j = (r.comp (U u l).subtype).baseChange D from
        (LinearMap.baseChange_comp _ _).symm,hr,LinearMap.baseChange_id]
  let g := (LinearMap.id - j.comp t).comp (V u).subtype
  have he : W u l = g.ker := by
    ext x
    change (x.val ∈ j.range) ↔ x.val - j (t x.val) = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨y,hy⟩
      rw [← hy]
      exact congrArg j (LinearMap.congr_fun ht y).symm
    · exact fun h => ⟨_,h.symm⟩
  rw [he]
  exact split_kernel (R := D) (M := ↥(V u)) (N := D ⊗[ℤ] M) g

omit [Module.Finite ℤ M] [Module.Free ℤ M] in
theorem line_disjoint (hu : Function.Injective u) (m : Lines p) (hne : l ≠ m) :
    Disjoint (U u l) (U u m) := by
  have hd : Disjoint l.val m.val := by
    by_contra h
    have h' : l.val ⊓ m.val ≠ ⊥ := fun he => h (disjoint_iff.mpr he)
    have hp' : 0 < finrank K ↥(l.val ⊓ m.val) := by
      apply finrank_pos_iff.mpr
      exact Submodule.nontrivial_iff_ne_bot.mpr h'
    apply hne
    exact Subtype.ext ((Submodule.eq_of_le_of_finrank_le inf_le_left
      (l.property.le.trans hp')).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right
        (m.property.le.trans hp')))
  refine Submodule.disjoint_def.mpr fun x hx hy => hu ?_
  have hv := Submodule.disjoint_def.mp hd (inc p (u x))
    ((Submodule.Quotient.mk_eq_zero l.val).mp hx) ((Submodule.Quotient.mk_eq_zero m.val).mp hy)
  rw [map_zero]
  exact Prod.ext (IsFractionRing.injective D K ((congrArg Prod.fst hv).trans
      (map_zero (algebraMap D K)).symm))
    (IsFractionRing.injective D K ((congrArg Prod.snd hv).trans
      (map_zero (algebraMap D K)).symm))

theorem pair_bound (hu : Function.Injective u) (m : Lines p) (hne : l ≠ m) :
    finrank ℤ (U u l) + finrank ℤ (U u m) ≤ finrank ℤ M := by
  rw [← Module.finrank_prod]
  let i := (U u l).subtype.coprod (U u m).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := i)
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨x,y⟩ (h : x.val + y.val = 0)
  have he := eq_neg_of_add_eq_zero_left h
  have hx := Submodule.disjoint_def.mp (line_disjoint u l hu m hne) x.val x.property
    (he.symm ▸ (U u m).neg_mem y.property)
  exact Prod.ext (Subtype.ext hx) (Subtype.ext (by simpa [hx] using h))

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000
theorem rank_cost (hu : Function.Injective u) (hl : 2 ≤ finrank D (W u l)) :
    3 ≤ finrank ℤ (U u l) := by
  let : AddCommGroup ↥(W u l) :=
    @Submodule.addCommGroup D ↥(V u) _ (V u).addCommGroup _ (W u l)
  have : Module.Free D (V u) := Module.free_of_finite_type_torsion_free' (R := D) (M := ↥(V u))
  have : Module.Free D (W u l) := Module.free_of_finite_type_torsion_free' (R := D) (M := ↥(W u l))
  let A := (liftLine u l).range
  let i := (V u).subtype.comp (W u l).subtype
  have hi (x : W u l) : i x ∈ A := x.property
  have ii : Function.Injective i :=
    (V u).subtype_injective.comp (W u l).subtype_injective
  have hle : finrank D A ≤ finrank ℤ (U u l) :=
    (liftLine u l).finrank_range_le.trans (Module.finrank_baseChange.le)
  have hm : finrank D (W u l) ≤ finrank D A :=
    finrank_le_finrank_of_injective (f := i.codRestrict A hi)
      (fun _ _ h => ii (congrArg A.subtype h))
  have : Nontrivial (U u l) := finrank_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (hl.trans (hm.trans hle)))
  obtain ⟨x,hx⟩ := exists_ne (0 : U u l)
  let v : D ⊗[ℤ] M := 1 ⊗ₜ[ℤ] x.val
  have hv : v ∈ A := ⟨1 ⊗ₜ[ℤ] x,LinearMap.baseChange_tmul _ _ _⟩
  have hv' : evalPlane u v ≠ 0 := by
    rw [show evalPlane u v = u x.val from
      (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)]
    exact fun h => hx (Subtype.ext (hu (h.trans (map_zero u).symm)))
  let g := i.coprod (LinearMap.toSpanSingleton D _ v)
  have hg (z : (W u l) × D) : g z ∈ A := A.add_mem (hi z.1) (A.smul_mem z.2 hv)
  have ig : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨y,c⟩ (h : i y + c • v = 0)
    have hy : evalPlane u (i y) = 0 := y.val.property
    have hh := congrArg (evalPlane u) h
    rw [map_add,hy,zero_add,map_smul,map_zero] at hh
    have hc := (smul_eq_zero.mp hh).resolve_right hv'
    rw [hc,zero_smul,add_zero] at h
    exact Prod.ext (ii (h.trans (map_zero i).symm)) hc
  have hl' := finrank_le_finrank_of_injective (f := g.codRestrict A hg)
    (fun _ _ h => ig (congrArg A.subtype h))
  rw [Module.finrank_prod,Module.finrank_self] at hl'
  exact (Nat.succ_le_succ hl).trans (hl'.trans hle)

theorem unique_large (hu : Function.Injective u) (hm : finrank ℤ M ≤ 5)
    (i j : Lines p) (hij : i ≠ j) (hi : 2 ≤ finrank D (W u i)) (hj : 2 ≤ finrank D (W u j)) :
    False := by
  have := pair_bound u i hu j hij
  have h₁ := rank_cost u i hu hi
  have h₂ := rank_cost u j hu hj
  omega

end
end IntegralLines
