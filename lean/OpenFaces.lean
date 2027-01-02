module

public import IntegralConnecting

/-!
Passage from punctured cycles to pairs of homology classes with matching
restrictions. Every matching pair of numerators lifts at exactly that level.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)


def both (i : ℕ) (z : K.near x y 0 i) : K.d.ker × K.d.ker :=
  let h := (K.near_zero x y i _).mp z.property
  (⟨z.val.1,h.1.trans (smul_zero _)⟩,⟨z.val.2.1,h.2.1.trans (smul_zero _)⟩)

def bothMap (i : ℕ) : K.near x y 0 i →ₗ[R] K.First × K.First where
  toFun z := (Submodule.Quotient.mk (K.both x y i z).1,
    Submodule.Quotient.mk (K.both x y i z).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def faces (i : ℕ) : K.HOne x y 0 i →ₗ[R] K.First × K.First :=
  (K.relations x y 0 i).liftQ (K.bothMap x y i) (by
    intro z hz
    have h : z.val ∈ K.discarded x y 0 i := hz
    obtain ⟨_,⟨⟨u,v,w⟩,rfl⟩,_,⟨b,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    rw [lsmul_apply,zero_smul,add_zero] at e
    apply Prod.ext
    · change Submodule.Quotient.mk (p := K.b.range.comap K.d.ker.subtype)
        (K.both x y i z).1 = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨u,congrArg Prod.fst e⟩
    · change Submodule.Quotient.mk (p := K.b.range.comap K.d.ker.subtype)
        (K.both x y i z).2 = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨v,congrArg (fun t => t.2.1) e⟩)

theorem faces_mk (i : ℕ) (z : K.near x y 0 i) :
    K.faces x y i (Submodule.Quotient.mk z) = (Submodule.Quotient.mk (K.both x y i z).1,
      Submodule.Quotient.mk (K.both x y i z).2) := rfl

theorem faces_match (i : ℕ) (v : K.HOne x y 0 i) :
    x^i • (K.faces x y i v).2 = y^i • (K.faces x y i v).1 := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [faces_mk,← sub_eq_zero,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  exact ⟨z.val.2.2,((K.near_zero x y i _).mp z.property).2.2⟩

theorem faces_shift (i j : ℕ) (h : i ≤ j) (v : K.HOne x y 0 i) :
    K.faces x y j (K.pushOne x y 0 i j h v) =
      (x^(j-i) • (K.faces x y i v).1, y^(j-i) • (K.faces x y i v).2) := by
  obtain ⟨_,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

theorem lift_faces (i : ℕ) (u v : K.First) (h : x ^ i • v - y ^ i • u = 0) :
    ∃ z : K.HOne x y 0 i, K.faces x y i z = (u,v) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨w,hw⟩ := (show (x^i • b.val - y^i • a.val) ∈ K.b.range from h)
  have hc : (a.val,b.val,w) ∈ K.near x y 0 i :=
    (K.near_zero x y i _).mpr ⟨(show K.d _ = 0 from a.property).trans
      (smul_zero _).symm,(show K.d _ = 0 from b.property).trans (smul_zero _).symm,hw⟩
  exact ⟨Submodule.Quotient.mk ⟨_,hc⟩,rfl⟩

end Support.Low
end
