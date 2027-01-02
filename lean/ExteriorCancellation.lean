module

public import AllDegreeComparison

/-!
If a left inverse exists up to a scalar a, its action on degree n
is a left inverse up to a^n, even after tensoring with principal parts.
Freeness allows cancellation over the integral coefficient domain.
-/

@[expose] public section
noncomputable section
namespace PrincipalParts
open Module TensorProduct
open scoped TensorProduct
variable {A D V W : Type} [CommRing A] [CommRing D] [Algebra D A] [AddCommGroup V]
  [AddCommGroup W] [Module D V] [Module D W] (f h : A) (n : ℕ)
  (g : V →ₗ[D] W) (r : W →ₗ[D] V) {a : D} (hr : ∀ z, r (g z) = a • z)

theorem exterior_scalar (a : D) :
    exteriorPower.map n (a • (LinearMap.id : V →ₗ[D] V)) =
      a^n • (LinearMap.id : (⋀[D]^n V) →ₗ[D] (⋀[D]^n V)) := by
  apply exteriorPower.linearMap_ext
  ext v : 1
  change exteriorPower.map n (a • (LinearMap.id : V →ₗ[D] V)) (exteriorPower.ιMulti D n v) =
    a^n • exteriorPower.ιMulti D n v
  rw [exteriorPower.map_apply_ιMulti]
  change (exteriorPower.ιMulti D n) (fun i => a • v i) = _
  simpa using (exteriorPower.ιMulti D n).map_smul_univ (fun _ => a) v

include hr in
theorem exterior_cancellation (z : H f h ⊗[D] (⋀[D]^n V)) :
    onExterior f h n r (onExterior f h n g z) = a^n • z := by
  have he : r.comp g = a • LinearMap.id := LinearMap.ext hr
  induction z using TensorProduct.inductionOn with
  | tmul b w =>
    rw [onExterior_tmul,onExterior_tmul,← LinearMap.comp_apply,← exteriorPower.map_comp,he,
      exterior_scalar,LinearMap.smul_apply,LinearMap.id_apply,tmul_smul]
  | add z w hz hw => rw [map_add,map_add,hz,hw,smul_add]

include hr in
theorem exterior_cancel_inj [IsDomain D] [Free D (H f h)] [Free D V] (ha : a ≠ 0) :
    Function.Injective (onExterior f h n g) := by
  intro z w e
  apply smul_right_injective (H f h ⊗[D] (⋀[D]^n V)) (pow_ne_zero n ha)
  exact (exterior_cancellation f h n g r hr z).symm.trans
    ((congrArg (onExterior f h n r) e).trans (exterior_cancellation f h n g r hr w))

end PrincipalParts
end
