module

public import ExteriorReading
public import MarkedBasis

/-!
Reading a lifted exterior vector after multiplication on the diagonal
is independent of the chosen integral basis, at each denominator.
-/

@[expose] public section
noncomputable section
namespace KoszulExterior
open Module SeriesLocal PrincipalParts
open scoped TensorProduct
variable {A E D G I J : Type} [CommRing A] [CommRing E] [CommRing D] [AddCommGroup G]
  [Algebra D A] [Algebra A E] [Algebra D E] [IsScalarTower D A E]
  [Fintype J] [Fintype I] (b : Basis J ℤ G) (c : Basis I ℤ G)
  {x y : A} {μ : E →ₐ[A] A} {k : ℕ}

theorem linear_same {v w : J → E} (h : (vectors μ.toRingHom).map v = (vectors μ.toRingHom).map w) :
    Congruent x y μ k v w := by
  intro t
  congr 1
  conv_lhs => rw [← (Pi.basisFun E J).sum_repr v]
  conv_rhs => rw [← (Pi.basisFun E J).sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,Pi.basisFun_repr]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun r => r * μ (t (Pi.basisFun E J j)))
    (congrFun h j))

variable (D) in
theorem lift_letter (u : (D ⊗[ℤ] G) →ₗ[D] (J → E))
    (hu : ∀ j, u ((b.baseChange D) j) = Pi.basisFun E J j) (z : G) :
    u ((1:D) ⊗ₜ[ℤ] z) = coords b E z := by
  let f := (u.restrictScalars ℤ).comp (TensorProduct.mk ℤ D G 1)
  have he : f = coords b E := by
    refine b.ext (fun i => ?_)
    change u ((1:D) ⊗ₜ[ℤ] b i) = _
    rw [← Basis.baseChange_apply,hu,coords,Basis.constr_basis]
  exact LinearMap.congr_fun he z

theorem exterior_id {V : Type} [AddCommGroup V] [Module D V]
    (n : ℕ) (z : H x y ⊗[D] (⋀[D]^n V)) : onExterior x y n LinearMap.id z = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb]
  | tmul a v => rw [onExterior_tmul,exteriorPower.map_id,LinearMap.id_apply]

variable [LinearOrder I] [LinearOrder J] (D) in
theorem read_lifted (φ : (I → E) →ₗ[E] (J → E))
    (h : ∀ i, (vectors μ.toRingHom).map (φ (Pi.basisFun E I i)) = coords b A (c i))
    (n : ℕ) (w : ⋀[E]^n (I → E)) :
    readTop x y μ ((b.baseChange D).exteriorPower n)
      ((Pi.basisFun E J).exteriorPower n) k (exteriorPower.map n φ w) =
    readTop x y μ ((c.baseChange D).exteriorPower n)
      ((Pi.basisFun E I).exteriorPower n) k w := by
  let u := (b.baseChange D).constr D (Pi.basisFun E J)
  have hu (j) : u (b.baseChange D j) = Pi.basisFun E J j :=
    (b.baseChange D).constr_basis D _ j
  refine (read_corrected n (b.baseChange D) (Pi.basisFun E J)
    (c.baseChange D) (Pi.basisFun E I) LinearMap.id u hu φ ?_ w).trans (exterior_id n _)
  intro i
  apply linear_same
  rw [h,LinearMap.id_apply,Basis.baseChange_apply,lift_letter D b u hu]
  funext j
  simp only [vectors_apply,coords_apply,map_intCast]

end KoszulExterior
end
