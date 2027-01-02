module

public import OpenOne

/-!
The connecting map on punctured homology evaluated on the overlap
numerator. Surjectivity of lifting identifies the complete image modulo
a scalar with the reduction of the integral image.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q F : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  [AddCommGroup F] [Module R F] (K : Low R T P L Q) (x y : R)

structure Reading (s : ℕ → L →ₗ[R] F) : Prop where
  vanish : ∀ i w, w ∈ K.thickBound (x^i) (y^i) → s i w = 0
  compatible : ∀ i k w, s (i+k) ((x*y)^k • w) = s i w

theorem near_zero (i : ℕ) (z : P × P × L) :
    z ∈ K.near x y 0 i ↔ K.Cycle (x^i) (y^i) 0 z.1 z.2.1 z.2.2 := by
  rw [near_iff]
  simp only [zero_smul,exists_const,diff_apply,Cycle,smul_zero,
    show (0:T × T × P) = (0,0,0) from rfl,
    Prod.mk.injEq,sub_eq_zero]
  simp [eq_comm]

namespace Reading
variable {K x y} {s : ℕ → L →ₗ[R] F} (H : K.Reading x y s) (q : R)
local notation "N" => LinearMap.range (lsmul R F q)
include H

def level (i : ℕ) : K.HOne x y q i →ₗ[R] (F ⧸ N) :=
  (K.relations x y q i).liftQ ((N).mkQ.comp ((s i).comp
    (((snd R P L).comp (snd R P (P × L))).comp (K.near x y q i).subtype))) (by
      intro z hz
      have hh : z.val ∈ K.discarded x y q i := hz
      obtain ⟨_,⟨t,rfl⟩,_,⟨u,rfl⟩,e⟩ := Submodule.mem_sup.mp hh
      change (N).mkQ (s i z.val.2.2) = 0
      have hv : (K.upper.diff x y i t).2.2 ∈ K.thickBound (x^i) (y^i) :=
        ⟨t.1,t.2.1,-t.2.2,by rw [map_neg,← sub_eq_add_neg]; rfl⟩
      rw [← e,Prod.snd_add,Prod.snd_add,map_add,H.vanish _ _ hv,zero_add,
        lsmul_apply,Prod.smul_snd,Prod.smul_snd,map_smul,
        Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨_,rfl⟩)

theorem level_mk (i : ℕ) (w : K.near x y q i) :
    H.level q i (Submodule.Quotient.mk w) = (N).mkQ (s i w.val.2.2) := rfl

theorem agree (i j : ℕ) (h : i ≤ j) (z : K.HOne x y q i) :
    H.level q j (K.pushOne x y q i j h z) = H.level q i z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [pushOne_mk,level_mk,level_mk]
  have hh := H.compatible i (j-i) w.val.2.2
  rw [Nat.add_sub_of_le h] at hh
  exact congrArg (N).mkQ hh

def delta : K.OpenOne x y q →ₗ[R] (F ⧸ N) :=
  Module.DirectLimit.lift R ℕ _ _ (H.level q) (H.agree q)

theorem value (i : ℕ) (w : K.near x y q i) :
    H.delta q (K.oneAt x y q i (Submodule.Quotient.mk w)) = (N).mkQ (s i w.val.2.2) :=
  Module.DirectLimit.lift_of (H.level q) (H.agree q) _

theorem image (hs : Function.Surjective (K.openReduce x y q)) (z : F ⧸ N) :
    z ∈ (H.delta q).range ↔
      ∃ (i : ℕ) (a b : P) (w : L), K.Cycle (x^i) (y^i) 0 a b w ∧ (N).mkQ (s i w) = z := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨t,rfl⟩ := hs v
    obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 t
    rw [reduce_value,value]
    exact ⟨i,_,_,_,(K.near_zero _ _ _ _).mp w.property,rfl⟩
  rintro ⟨i,a,b,w,h,rfl⟩
  let u : K.near x y 0 i := ⟨(a,b,w),(K.near_zero _ _ _ _).mpr h⟩
  exact ⟨_,H.value q i (K.rawReduce x y q i u)⟩

end Reading
end Support.Low
end
