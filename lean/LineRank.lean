module

public import LineGenerator

/-!
The actual integral line lattice splits as its kernel and one
free summand whenever the intersection is nonzero. In particular the
rank of W is exactly one less than that of the intersection.
-/

@[expose] public section

noncomputable section
namespace IntegralLines
open Module TensorProduct
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (l : Lines p)
local notation "D" => PadicInt p
local notation "T" => (PadicInt p ⊗[ℤ] G)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000

theorem pure_line (x : U e l) : (1:D) ⊗ₜ[ℤ] x.val ∈ (liftLine e l).range :=
  ⟨1 ⊗ₜ[ℤ] x,LinearMap.baseChange_tmul _ _ _⟩

theorem evaluate_pure (x : G) : evalPlane e ((1:D) ⊗ₜ[ℤ] x) = e x :=
  (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)

theorem decompose_line {α : U e l}
    (ht : ∀ x : U e l, ∃ s : D, e x.val = s • e α.val)
    (S : Submodule D T)
    (hs : ∀ x : U e l, ∀ s : D, e x.val = s • e α.val →
      (1:D) ⊗ₜ[ℤ] x.val - s • ((1:D) ⊗ₜ[ℤ] α.val) ∈ S)
    {v : T} (hv : v ∈ (liftLine e l).range) :
    ∃ t : D, evalPlane e v = t • e α.val ∧ v - t • ((1:D) ⊗ₜ[ℤ] α.val) ∈ S := by
  obtain ⟨w,rfl⟩ := hv
  induction w using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨s,he⟩ := ht x
    rw [liftLine,LinearMap.baseChange_tmul,Submodule.subtype_apply]
    refine ⟨r*s,?_,?_⟩
    · rw [evalPlane,LinearMap.liftBaseChange_tmul,he,mul_smul]
    have h := S.smul_mem r (hs x s he)
    rwa [smul_sub,← mul_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
  | add a b ha hb =>
    obtain ⟨s,ha,ha'⟩ := ha
    obtain ⟨t,hb,hb'⟩ := hb
    rw [map_add]
    refine ⟨s+t,by rw [map_add,ha,hb,add_smul],?_⟩
    rw [add_smul,add_sub_add_comm]
    exact S.add_mem ha' hb'

theorem zero_intersection (h : ∀ x : U e l, x.val = 0) : W e l = ⊥ := by
  have hz (y : D ⊗[ℤ] (U e l)) : liftLine e l y = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul r x => rw [liftLine,LinearMap.baseChange_tmul,Submodule.subtype_apply,h,tmul_zero]
    | add _ _ ha hb => rw [map_add,ha,hb,add_zero]
  apply bot_unique
  intro x hx
  obtain ⟨y,hy⟩ := hx
  rw [Submodule.mem_bot]
  exact Subtype.ext (hy.symm.trans (hz y))

variable [Module.Finite ℤ G] [Module.Free ℤ G]

omit [Module.Free ℤ G] in
theorem lift_injective : Function.Injective (liftLine e l) := by
  have : Module.IsTorsionFree ℤ ((ℚ_[p] × ℚ_[p]) ⧸ l.val) :=
    Module.IsTorsionFree.trans ℚ_[p]
  obtain ⟨r,hr⟩ := split_kernel (quotientLine e l)
  have ht : (r.baseChange D).comp (liftLine e l) = LinearMap.id := by
    rw [liftLine,← LinearMap.baseChange_comp,hr,LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (g := r.baseChange D) (fun x => LinearMap.congr_fun ht x)

set_option maxHeartbeats 800000 in
theorem line_rank (he : Function.Injective e) (hl : Nontrivial (U e l)) :
    finrank D (W e l) + 1 = finrank ℤ (U e l) := by
  let : AddCommGroup ↥(W e l) :=
    @Submodule.addCommGroup D ↥(V e) _ (V e).addCommGroup _ (W e l)
  have : Module.Free D (V e) := Module.free_of_finite_type_torsion_free' (R := D) (M := ↥(V e))
  have : Module.Free D (W e l) := Module.free_of_finite_type_torsion_free' (R := D) (M := ↥(W e l))
  obtain ⟨x,hx⟩ := exists_ne (0 : U e l)
  obtain ⟨a,ha,ht⟩ := integral_generator e l
    ⟨x,fun h => hx (Subtype.ext (he (h.trans (map_zero e).symm)))⟩
  let A := (liftLine e l).range
  let v : T := 1 ⊗ₜ[ℤ] a.val
  have hv : v ∈ A := pure_line e l a
  let i := (V e).subtype.comp (W e l).subtype
  have ii : Function.Injective i := (V e).subtype_injective.comp (W e l).subtype_injective
  let g := i.coprod (LinearMap.toSpanSingleton D _ v)
  have hg (z : (W e l) × D) : g z ∈ A := A.add_mem z.1.property (A.smul_mem z.2 hv)
  have ig : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨y,c⟩ (h : i y + c • v = 0)
    have hy : evalPlane e (i y) = 0 := y.val.property
    have hh := congrArg (evalPlane e) h
    rw [map_add,hy,zero_add,map_smul,evaluate_pure,map_zero] at hh
    have hc := (smul_eq_zero.mp hh).resolve_right ha
    rw [hc,zero_smul,add_zero] at h
    exact Prod.ext (ii (h.trans (map_zero i).symm)) hc
  have is : Function.Surjective (g.codRestrict A hg) := by
    rintro ⟨y,hy⟩
    obtain ⟨c,hc,_⟩ := decompose_line e l ht ⊤ (fun _ _ _ => trivial) hy
    have h₀ : y - c • v ∈ V e := by
      rw [LinearMap.mem_ker,map_sub,map_smul,evaluate_pure,hc,sub_self]
    let t : W e l := ⟨⟨y - c • v,h₀⟩,A.sub_mem hy (A.smul_mem c hv)⟩
    exact ⟨(t,c),Subtype.ext (sub_add_cancel y (c • v))⟩
  have hd := (LinearEquiv.ofBijective (g.codRestrict A hg)
    ⟨fun _ _ h => ig (congrArg A.subtype h),is⟩).finrank_eq
  rw [finrank_prod,finrank_self,show finrank D A = _ from
    LinearMap.finrank_range_of_inj (lift_injective e l),finrank_baseChange] at hd
  exact hd

end IntegralLines
end
