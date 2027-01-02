module

public import SupportedLimit

/-!
An isomorphism of four-term segments preserves augmented cycles and
boundaries. It commutes with every denominator change and thus gives
a linear equivalence on supported homology.
-/

@[expose] public section
noncomputable section
namespace Support.Low
open Module
variable {E T P L Q T' P' L' Q' : Type} [CommRing E]
  [AddCommGroup T] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [Module E T] [Module E P] [Module E L] [Module E Q]
  [AddCommGroup T'] [AddCommGroup P'] [AddCommGroup L'] [AddCommGroup Q']
  [Module E T'] [Module E P'] [Module E L'] [Module E Q']
  {K : Low E T P L Q} {K' : Low E T' P' L' Q'}

structure Iso (K : Low E T P L Q) (K' : Low E T' P' L' Q') where
  t : T ≃ₗ[E] T'
  p : P ≃ₗ[E] P'
  l : L ≃ₗ[E] L'
  q : Q ≃ₗ[E] Q'
  d : ∀ u, t (K.d u) = K'.d (p u)
  b : ∀ w, p (K.b w) = K'.b (l w)
  c : ∀ s, l (K.c s) = K'.c (q s)

namespace Iso
variable (φ : Iso K K') (x y : E)

def inv : Iso K' K where
  t := φ.t.symm
  p := φ.p.symm
  l := φ.l.symm
  q := φ.q.symm
  d u := by apply φ.t.injective; rw [LinearEquiv.apply_symm_apply,φ.d,LinearEquiv.apply_symm_apply]
  b w := by apply φ.p.injective; rw [LinearEquiv.apply_symm_apply,φ.b,LinearEquiv.apply_symm_apply]
  c s := by apply φ.l.injective; rw [LinearEquiv.apply_symm_apply,φ.c,LinearEquiv.apply_symm_apply]

def cycleMap : K.cycles x y →ₗ[E] K'.cycles x y where
  toFun z := ⟨(φ.t z.val.1,φ.p z.val.2.1,φ.p z.val.2.2.1,φ.l z.val.2.2.2), by
    have hz := z.property
    change K.Cycle x y _ _ _ _ at hz
    change K'.Cycle x y _ _ _ _
    exact ⟨by rw [← φ.d,hz.1,map_smul],by rw [← φ.d,hz.2.1,map_smul],
      by rw [← φ.b,hz.2.2,map_sub,map_smul,map_smul]⟩⟩
  map_add' z w := by apply Subtype.ext; simp
  map_smul' r z := by apply Subtype.ext; simp

theorem takes_bounds : K.bounds x y ≤ (K'.bounds x y).comap (φ.cycleMap x y) := by
  intro z hz
  obtain ⟨r,a,b,q,h1,h2,h3,h4⟩ := hz
  refine ⟨φ.p r,φ.l a,φ.l b,φ.q q,?_,?_,?_,?_⟩
  · change φ.t z.val.1 = _
    rw [h1,φ.d]
  · change φ.p z.val.2.1 = _
    rw [h2,map_add,map_smul,φ.b]
  · change φ.p z.val.2.2.1 = _
    rw [h3,map_add,map_smul,φ.b]
  change φ.l z.val.2.2.2 = _
  rw [h4,map_add,map_sub,map_smul,map_smul,φ.c]

def atStage : K.H x y →ₗ[E] K'.H x y :=
  (K.bounds x y).mapQ _ (φ.cycleMap x y) (φ.takes_bounds x y)

theorem compatible {f h : E} (e : Change x y f h) (u : K.H x y) :
    φ.atStage f h (K.enlarge e u) = K'.enlarge e (φ.atStage x y u) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  change Submodule.Quotient.mk (φ.cycleMap f h (K.transition e z)) =
    Submodule.Quotient.mk (K'.transition e (φ.cycleMap x y z))
  congr 1
  apply Subtype.ext
  simp [cycleMap,transition]

variable (A : Type) [CommRing A] [Algebra A E]
  [Module A T] [Module A P] [Module A L]
  [IsScalarTower A E T] [IsScalarTower A E P] [IsScalarTower A E L]
  [Module A T'] [Module A P'] [Module A L']
  [IsScalarTower A E T'] [IsScalarTower A E P'] [IsScalarTower A E L']

def forward : K.Supported x y A →ₗ[A] K'.Supported x y A :=
  Module.DirectLimit.lift A ℕ _ _ (fun i =>
    (K'.into x y A i).comp ((φ.atStage (x^i) (y^i)).restrictScalars A)) (by
    intro i j h z
    change K'.into x y A j (φ.atStage _ _ (K.enlarge (nextPair x y i j h) z)) = _
    rw [compatible]
    exact Module.DirectLimit.of_f (f := K'.advance x y A) (hij:=h)
      (x:=φ.atStage (x^i) (y^i) z))

theorem forward_mk (i : ℕ) (z : K.cycles (x^i) (y^i)) :
    φ.forward x y A (K.into x y A i (Submodule.Quotient.mk z)) =
      K'.into x y A i (Submodule.Quotient.mk (φ.cycleMap _ _ z)) := by
  unfold forward
  exact Module.DirectLimit.lift_of (f:=K.advance x y A) (P:=K'.Supported x y A) (i:=i)
    (fun i => (K'.into x y A i).comp ((φ.atStage (x^i) (y^i)).restrictScalars A))
    _ (Submodule.Quotient.mk z)

theorem inverse (z : K.Supported x y A) :
    φ.inv.forward x y A (φ.forward x y A z) = z := by
  obtain ⟨i,u,rfl⟩ := K.representative x y A z
  rw [forward_mk,forward_mk]
  congr 2
  apply Subtype.ext
  simp [cycleMap,inv]

def onSupport : K.Supported x y A ≃ₗ[A] K'.Supported x y A :=
  LinearEquiv.ofLinearMap (φ.forward x y A) (φ.inv.forward x y A)
    (LinearMap.ext (φ.inv.inverse x y A)) (LinearMap.ext (φ.inverse x y A))

theorem onSupport_mk (i : ℕ) (z : K.cycles (x^i) (y^i)) :
    φ.onSupport x y A (K.into x y A i (Submodule.Quotient.mk z)) =
      K'.into x y A i (Submodule.Quotient.mk (φ.cycleMap _ _ z)) :=
  φ.forward_mk x y A i z

end Iso
end Support.Low
end
