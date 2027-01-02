module

public import ThickKernel

/-!
Projection of a free Koszul complex, deleting coordinates while changing
the coefficient ring. The map commutes with the contraction in every
exterior degree. The coefficient kernel is detected on exterior bases.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module Support
variable {R S I P : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
    (q : R →+* S)
local notation "U" => I → R
local notation "W" => I → S

theorem send_onto (h : Function.Surjective q) (n : ℕ) :
    Function.Surjective (send (I:=I) q n) := by
  intro w
  induction w using span with
  | pure v =>
    choose x hx using fun i j => h (v i j)
    exact ⟨exteriorPower.ιMulti R _ x,by rw [send_pure,show (fun i => q ∘ x i) = v from
      funext fun i => funext (hx i)]⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | smul a u hu =>
    obtain ⟨r,rfl⟩ := h a
    obtain ⟨v,rfl⟩ := hu
    exact ⟨r • v,map_smulₛₗ _ _ _⟩

theorem send_ker [Fintype I] {x y : R} (h : ∀ t, q t = 0 → t ∈ multiples R x y)
    (n : ℕ) (w : ⋀[R]^n U) (hw : send q n w = 0) :
    w ∈ multiples (⋀[R]^n U) x y := by
  let : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin _).injective
  rw [coordinate ((Pi.basisFun R I).exteriorPower n)]
  intro j
  apply h
  rw [← send_repr,hw,map_zero,Finsupp.zero_apply]

variable (π : P →ₗ[R] (I → R))

def drop (n : ℕ) : (⋀[R]^n P) →ₛₗ[q] (⋀[S]^n W) :=
  (send q n).comp (exteriorPower.map n π)

theorem drop_pre (n : ℕ) (v : P) (w : ⋀[R]^n P) :
    drop q π (n+1) (prepend n v w) = prepend n (q ∘ π v) (drop q π n w) := by
  rw [drop,LinearMap.comp_apply,pre_map,send_prepend]; rfl

theorem drop_boundary {d : P →ₗ[R] R} {d' : (I → S) →ₗ[S] S}
    (h : ∀ v, q (d v) = d' (q ∘ π v)) (n : ℕ) (w : ⋀[R]^(n+1) P) :
    drop q π n (boundary d n w) = boundary d' n (drop q π (n+1) w) := by
  induction n with
  | zero =>
    induction w using pre_generators with
    | pre v t => rw [initial_rule,map_smulₛₗ,h,drop_pre,initial_rule]
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul r x hx => simp only [map_smul,map_smulₛₗ,hx]
  | succ n ih =>
    induction w using pre_generators with
    | pre v t => rw [prefix_rule,map_sub,map_smulₛₗ,h,drop_pre,drop_pre,prefix_rule,ih]
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul r x hx => simp only [map_smul,map_smulₛₗ,hx]

end KoszulExterior
end
