module

public import PuncturedGerms

/-!
The punctured first homology is a direct sum of stalks. The isomorphism
takes restriction of a global class to its actual germs.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  {A : Type} [CommRing A] {K : Low R T P L Q} {S : Points A} {g : A →+* R} {x y : A}


namespace StalkData
variable [IsNoetherianRing A] (H : StalkData K S g x y)

theorem onto : Function.Surjective H.germs := by
  intro z
  obtain ⟨i,u,v,h,hu,hv⟩ := H.left.glue H.right z
  obtain ⟨w,hw⟩ := K.lift_faces (g x) (g y) i u v h
  refine ⟨K.oneAt (g x) (g y) 0 i w, DFinsupp.ext ?_⟩
  intro q
  rw [H.germs_at]
  rcases H.cover q with hx | hy
  · apply S.cancel_power g q hx i
    dsimp only
    rw [(H.value_spec _ _ _).1,hw,hu q hx]
  · apply S.cancel_power g q hy i
    dsimp only
    rw [(H.value_spec _ _ _).2,hw,hv q hy]

theorem injective : Function.Injective H.germs := by
  let : AddCommGroup (K.OpenOne (g x) (g y) 0) := Module.addCommMonoidToAddCommGroup R
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨i,w,rfl⟩ := Module.DirectLimit.exists_of z
  change H.germs (K.oneAt (g x) (g y) 0 i w) = 0 at hz
  have he (q : S.set) : H.value i q w = 0 := by rw [← H.germs_at,hz]; rfl
  obtain ⟨k,hk⟩ := H.left.zero (K.faces (g x) (g y) i w).1 (fun q _ => by
    rw [← (H.value_spec _ _ _).1,he,smul_zero])
  obtain ⟨l,hl⟩ := H.right.zero (K.faces (g x) (g y) i w).2 (fun q _ => by
    rw [← (H.value_spec _ _ _).2,he,smul_zero])
  let j := i+(k+l)
  have hij : i ≤ j := Nat.le_add_right _ _
  rw [← Module.DirectLimit.of_f (f:=K.pushOne (g x) (g y) 0) (hij:=hij)]
  refine K.overlap_kernel (g x) (g y) (H.second.overlap y) j (K.pushOne _ _ _ i j hij w) ?_
  rw [faces_shift,show j-i=k+l by omega]
  apply Prod.ext
  · dsimp only
    rw [Nat.add_comm k l,pow_add,mul_smul,hk,smul_zero]
    rfl
  · dsimp only
    rw [pow_add,mul_smul,hl,smul_zero]
    rfl

/-- The stalk decomposition of degree one on the punctured two-open cover. -/
def decompose : K.OpenOne (g x) (g y) 0 ≃ₗ[R] S.SumAt g K.First :=
  LinearEquiv.ofBijective H.germs ⟨H.injective,H.onto⟩

theorem restrict (m : K.First) (q : S.set) :
    H.decompose (K.restrictOne (g x) (g y) m) q = S.germ g K.First q m := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [K.restrict_value _ _ 0]
  let w := K.enter (g x) (g y) 0 z
  change H.germs (K.oneAt (g x) (g y) 0 0 (Submodule.Quotient.mk w)) q = _
  rw [H.germs_at]
  have he := (H.value_spec 0 q (Submodule.Quotient.mk w)).1
  rw [pow_zero,one_smul,faces_mk] at he
  refine he.trans (congrArg _ (congrArg _ (Subtype.ext ?_)))
  change (g x)^0 • z.val = z.val
  rw [pow_zero,one_smul]

end StalkData
end Support.Low
end
