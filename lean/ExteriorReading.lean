module

public import ReadTop
public import WedgePrefix
public import AllDegreeComparison

/-!
Exterior powers and changes of lift. The full diagonal fraction
of a corrected wedge depends only on the reduced coordinates
of its factors at the chosen denominator.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open PrincipalParts Module
open scoped TensorProduct
variable {A E Q : Type} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup Q] [Module E Q] {x y : A} {μ : E →ₐ[A] A} {k : ℕ}

def Congruent (x y : A) (μ : E →ₐ[A] A) (k : ℕ) (v w : Q) : Prop :=
  ∀ t : Q →ₗ[E] E, atLevel x y k (μ (t v)) = atLevel x y k (μ (t w))

def insertAt (n : ℕ) (w : ⋀[E]^n Q) : Q →ₗ[E] (⋀[E]^(n+1) Q) where
  toFun v := prepend n v w
  map_add' _ _ := pre_add _ _ _ _
  map_smul' _ _ := pre_smul _ _ _ _

theorem Congruent.exterior (n : ℕ) {v w : Fin n → Q}
    (h : ∀ i, Congruent x y μ k (v i) (w i)) :
    Congruent x y μ k (exteriorPower.ιMulti E n v) (exteriorPower.ιMulti E n w) := by
  induction n with
  | zero =>
    rw [show v = w by exact Subsingleton.elim _ _]
    exact fun _ => rfl
  | succ n ih =>
    intro t
    rw [pre_multi,pre_multi]
    have hh := h 0 (t.comp (insertAt n (exteriorPower.ιMulti E n (Matrix.vecTail v))))
    exact hh.trans (ih (v:=Matrix.vecTail v) (w:=Matrix.vecTail w)
      (fun i => h i.succ) (t.comp (prepend n (w 0))))

theorem Congruent.read [Module A Q] [IsScalarTower A E Q]
    {D J V : Type} [CommRing D] [Algebra D A] [AddCommGroup V] [Module D V] [Fintype J]
    (b : Basis J D V) (c : Basis J E Q) {v w : Q} (h : Congruent x y μ k v w) :
    readTop x y μ b c k v = readTop x y μ b c k w := by
  rw [readTop_apply,readTop_apply]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun z => z ⊗ₜ[D] b j) (h (c.coord j)))


section Extension
variable {D W J : Type} [CommRing D] [Algebra D E] [AddCommGroup W] [Module D W]
  [Module D Q] [IsScalarTower D E Q]

def restrictMulti (E : Type) [CommRing E] {P : Type} [AddCommGroup P] [Module E P] [Module D P]
    [Algebra D E] [IsScalarTower D E P] (n : ℕ) : P [⋀^Fin n]→ₗ[D] (⋀[E]^n P) :=
  ⟨(exteriorPower.ιMulti E n).toMultilinearMap.restrictScalars D,
    fun v _ _ he hij => (exteriorPower.ιMulti E n).map_eq_zero_of_eq v he hij⟩

def extend (n : ℕ) (u : W →ₗ[D] Q) : (⋀[D]^n W) →ₗ[D] (⋀[E]^n Q) :=
  exteriorPower.alternatingMapLinearEquiv ((restrictMulti E n).compLinearMap u)

theorem extend_apply (n : ℕ) (u : W →ₗ[D] Q) (v : Fin n → W) :
    extend (E:=E) n u (exteriorPower.ιMulti D n v) = exteriorPower.ιMulti E n (u ∘ v) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem extend_basis [LinearOrder J] (n : ℕ) (b : Basis J D W) (c : Basis J E Q)
    (u : W →ₗ[D] Q) (hu : ∀ i, u (b i) = c i) (j : Set.powersetCard J n) :
    extend (E:=E) n u (b.exteriorPower n j) = c.exteriorPower n j := by
  rw [exteriorPower.basis_apply,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMulti_family,extend_apply]
  congr 1
  funext i
  exact hu _

end Extension

variable {D V W P I J : Type} [CommRing D] [Algebra D A] [Algebra D E] [IsScalarTower D A E]
  [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] [Module A Q]
  [Module D Q] [IsScalarTower D E Q] [IsScalarTower A E Q]
  [AddCommGroup P] [Module E P] [Module A P] [IsScalarTower A E P]
  [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]

theorem read_corrected (n : ℕ) (b : Basis J D W) (c : Basis J E Q)
    (r : Basis I D V) (t : Basis I E P) (g : V →ₗ[D] W)
    (u : W →ₗ[D] Q) (hu : ∀ i, u (b i) = c i)
    (s : P →ₗ[E] Q) (hs : ∀ i, Congruent x y μ k (s (t i)) (u (g (r i)))) (w : ⋀[E]^n P) :
    readTop x y μ (b.exteriorPower n) (c.exteriorPower n) k (exteriorPower.map n s w) =
      onExterior x y n g (readTop x y μ (r.exteriorPower n) (t.exteriorPower n) k w) := by
  rw [← (t.exteriorPower n).sum_repr w,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,readTop_scale,readTop_scale,map_smul,readTop_basis,onExterior_tmul,
    ← readTop_lift x y μ (b.exteriorPower n) (c.exteriorPower n)
      (extend (E:=E) n u) (extend_basis n b c u hu)]
  congr 1
  rw [exteriorPower.basis_apply,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMulti_family,exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti,extend_apply]
  exact (Congruent.exterior n (fun j => hs _)).read _ _

end KoszulExterior
end
