module

public import WindowIsomorphism
public import WedgePrefix
public import KoszulWindows

/-!
An invertible change of Koszul generators induces an isomorphism
in every window, including the two windows truncated at degree zero.
-/

@[expose] public section
noncomputable section
namespace KoszulExterior
open Module Support
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    (φ : P ≃ₗ[R] Q) {d : P →ₗ[R] R} {e : Q →ₗ[R] R}

def outside (n : ℕ) : (⋀[R]^n P) ≃ₗ[R] (⋀[R]^n Q) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n φ.toLinearMap)
    (exteriorPower.map n φ.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp [exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp]; simp [exteriorPower.map_id])

theorem map_boundary (h : ∀ v, d v = e (φ v)) (n : ℕ) (w : ⋀[R]^(n+1) P) :
    exteriorPower.map n φ.toLinearMap (boundary d n w) =
      boundary e n (exteriorPower.map (n+1) φ.toLinearMap w) := by
  induction n with
  | zero =>
    induction w using pre_generators with
    | pre v t => rw [initial_rule,map_smul,h,pre_map,initial_rule]; rfl
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul r x hx => simp only [map_smul,hx]
  | succ n ih =>
    induction w using pre_generators with
    | pre v t => rw [prefix_rule,map_sub,map_smul,h,pre_map,pre_map,prefix_rule,ih]; rfl
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul r x hx => simp only [map_smul,hx]

def oneEarlier : (n : ℕ) → prior R P n ≃ₗ[R] prior R Q n
  | 0 => LinearEquiv.ofSubsingleton (↥(⊥ : Submodule R (ExteriorAlgebra R P)))
      (↥(⊥ : Submodule R (ExteriorAlgebra R Q)))
  | n+1 => outside φ n

def twoEarlier : (n : ℕ) → beforeTwo R P n ≃ₗ[R] beforeTwo R Q n
  | 0 => LinearEquiv.ofSubsingleton (↥(⊥ : Submodule R (ExteriorAlgebra R P)))
      (↥(⊥ : Submodule R (ExteriorAlgebra R Q)))
  | n+1 => oneEarlier φ n

theorem map_lower (h : ∀ v, d v = e (φ v)) (n : ℕ) (w : ⋀[R]^n P) :
    oneEarlier φ n (lower d n w) = lower e n (outside φ n w) := by
  cases n with
  | zero => simp [lower]
  | succ n => exact map_boundary φ h n w

def windowIso (h : ∀ v, d v = e (φ v)) (n : ℕ) : (window d n).Iso (window e n) where
  t := twoEarlier φ n
  p := oneEarlier φ n
  l := outside φ n
  q := outside φ (n+1)
  d u := by
    cases n with
    | zero => simp [window,again]
    | succ k => exact map_lower φ h k u
  b := map_lower φ h n
  c := map_boundary φ h n

end KoszulExterior
end
