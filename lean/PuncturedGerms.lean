module

public import OpenOverlap
public import OverlapStalks

/-!
Evaluation of punctured homology at a prime. The two denominator identities
hold simultaneously, regardless of which chart is used to define the map.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  {A : Type} [CommRing A] {K : Low R T P L Q} {S : Points A} {g : A →+* R} {x y : A}


/-- Support conditions for the positive homology of the two-chart complex. -/
structure StalkData (K : Low R T P L Q) (S : Points A) (g : A →+* R) (x y : A) : Prop where
  cover : ∀ q : S.set, x ∉ q.val ∨ y ∉ q.val
  left : S.On g K.First x
  right : S.On g K.First y
  second : S.On g K.upper.First x

namespace StalkData
variable (H : StalkData K S g x y)

open scoped Classical in
def value (i : ℕ) (q : S.set) :
    K.HOne (g x) (g y) 0 i →ₗ[R] S.Stalk g K.First q :=
  if h : x ∉ q.val then
    (S.dividePower g K.First q h i).toLinearMap.comp ((S.germ g K.First q).comp
      ((fst R K.First K.First).comp (K.faces (g x) (g y) i)))
  else
    (S.dividePower g K.First q ((H.cover q).resolve_left h) i).toLinearMap.comp
      ((S.germ g K.First q).comp ((snd R K.First K.First).comp (K.faces (g x) (g y) i)))

theorem value_spec (i : ℕ) (q : S.set) (z : K.HOne (g x) (g y) 0 i) :
    g x ^ i • H.value i q z = S.germ g K.First q (K.faces (g x) (g y) i z).1 ∧
    g y ^ i • H.value i q z = S.germ g K.First q (K.faces (g x) (g y) i z).2 := by
  have he := congrArg (S.germ g K.First q) (K.faces_match (g x) (g y) i z)
  rw [map_smul, map_smul] at he
  by_cases hx : x ∉ q.val
  · have hh : g x ^ i • H.value i q z = S.germ g K.First q (K.faces (g x) (g y) i z).1 := by
      rw [value,dite_eq_left hx]
      exact S.times_divide g q hx i _
    refine ⟨hh,S.cancel_power g q hx i ?_⟩
    dsimp only
    rw [smul_comm,hh,he]
  · have hy := (H.cover q).resolve_left hx
    have hh : g y ^ i • H.value i q z = S.germ g K.First q (K.faces (g x) (g y) i z).2 := by
      rw [value,dite_eq_right hx]
      exact S.times_divide g q hy i _
    refine ⟨S.cancel_power g q hy i ?_,hh⟩
    dsimp only
    rw [smul_comm,hh,he]

theorem value_shift (i j : ℕ) (h : i ≤ j) (q : S.set) (z : K.HOne (g x) (g y) 0 i) :
    H.value j q (K.pushOne (g x) (g y) 0 i j h z) = H.value i q z := by
  rcases H.cover q with hx|hy
  · apply S.cancel_power g q hx j
    dsimp only
    rw [(H.value_spec _ _ _).1,faces_shift,map_smul,← (H.value_spec _ _ _).1,← mul_smul,
      ← pow_add,Nat.sub_add_cancel h]
  · apply S.cancel_power g q hy j
    dsimp only
    rw [(H.value_spec _ _ _).2,faces_shift,map_smul,← (H.value_spec _ _ _).2,← mul_smul,
      ← pow_add,Nat.sub_add_cancel h]

variable [IsNoetherianRing A]

theorem finite (i : ℕ) (z : K.HOne (g x) (g y) 0 i) :
    {q : S.set | H.value i q z ≠ 0}.Finite := by
  let f := K.faces (g x) (g y) i z
  refine ((H.left.finite f.1).union (H.right.finite f.2)).subset ?_
  intro q hq
  rcases H.cover q with hx|hy
  · refine Or.inl ⟨hx, fun hh => hq (S.cancel_power g q hx i ?_)⟩
    dsimp only
    rw [smul_zero,(H.value_spec _ _ _).1]; exact hh
  · refine Or.inr ⟨hy, fun hh => hq (S.cancel_power g q hy i ?_)⟩
    dsimp only
    rw [smul_zero,(H.value_spec _ _ _).2]; exact hh

def values (i : ℕ) : K.HOne (g x) (g y) 0 i →ₗ[R] S.SumAt g K.First where
  toFun z := Points.collect (fun q => H.value i q z) (H.finite i z)
  map_add' z w := DFinsupp.ext fun q => map_add (H.value i q) z w
  map_smul' r z := DFinsupp.ext fun q => map_smul (H.value i q) r z

def germs : K.OpenOne (g x) (g y) 0 →ₗ[R] S.SumAt g K.First :=
  Module.DirectLimit.lift R ℕ _ _ H.values (fun i j h z =>
    DFinsupp.ext fun q => H.value_shift i j h q z)

theorem germs_at (i : ℕ) (z : K.HOne (g x) (g y) 0 i) (q : S.set) :
    H.germs (K.oneAt (g x) (g y) 0 i z) q = H.value i q z := by
  unfold germs oneAt
  rw [Module.DirectLimit.lift_of]
  rfl

end StalkData
end Support.Low
end
