module

public import SupportPairs
public import AxisProjection

/-!
Regularity of the coordinate block on the unbalanced tensor in
arbitrary characteristic and with nilpotent coefficients, via polynomial
translation. Independent support pairs stay regular on the full tensor.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open MvPolynomial RingTheory.Sequence
open scoped TensorProduct

variable {T S I : Type} [CommRing T] [CommRing S]
  (a : I → T)
local notation "A" => MvPolynomial I T

theorem delta_cancel (i : I) (u : A) (h : delta a i * u = 0) : u = 0 := by
  let f : A →ₐ[T] A := aeval fun i => X i + (C (a i) : A)
  let g : A →ₐ[T] A := aeval fun i => X i - (C (a i) : A)
  have hi : g.comp f = AlgHom.id T A := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    simp [g,f]
  have hx : f (delta a i) = X i := by simp [f,delta]
  have he := congrArg f h
  rw [map_mul,hx,map_zero] at he
  have hz : f u = 0 := by
    ext m
    rw [← coeff_X_mul m i,he]
    simp
  have hh := DFunLike.congr_fun hi u
  rwa [AlgHom.comp_apply,AlgHom.id_apply,hz,map_zero,eq_comm] at hh

theorem all_deltas {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular A (l.map (delta a)) := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact IsWeaklyRegular.nil _ _
  | append_singleton s i ih =>
    rw [List.map_append,List.map_singleton,cancel_iff]
    refine ⟨ih (List.nodup_append.mp hl).1,?_⟩
    have hi : i ∉ s := fun h => (List.nodup_append.mp hl).2.2 i h i (by simp) rfl
    intro t ht
    have he : specialize a s (delta a i) = delta a i := by
      rw [delta,map_sub,specialize,aeval_X,ite_eq_right hi,aeval_C]
      rfl
    rw [← equations,RingHom.mem_ker] at ht ⊢
    change specialize a s (delta a i*t) = 0 at ht
    rw [map_mul,he] at ht
    exact delta_cancel a i _ ht


theorem all_rel (k : Type) [CommRing k] [Algebra k T] [Algebra k S]
    (u : I → T) (v : I → S) (hf : (aeval (R:=k) v).Flat)
    {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular (T ⊗[k] S) (l.map (rel k u v)) := by
  rw [← rel_map]
  exact transfer _ (poly_flat k v hf) (all_deltas u hl)

end DiagonalRegular
end

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra RingBalance MvPowerSeries DiagonalRegular RingTheory.Sequence
variable (B : Type) [CommRing B] [IsNoetherianRing B]
local notation "S" => MvPowerSeries Bool B
local notation "fl" => lft B (MvPowerSeries Bool B)

theorem flat_full : Module.Flat S (Full B) := by
  let := flat_series B Bool
  let := Module.Flat.trans B (MvPolynomial Bool B) S
  infer_instance

variable {G I : Type} [Group G] (χ : G →* MvPowerSeries Bool B)
  (b : Bool ⊕ I → G) (hb : ∀ j, χ (b (.inl j)) = 1 + X j)
local notation "a" => ratio B χ ∘ b

include hb in
theorem project_regular :
    IsWeaklyRegular (Full B) [a (.inl false),a (.inl true)] := by
  have hr := all_rel B (X : Bool → S) (X : Bool → S) (flat_variables B) (l:=[false,true]) (by simp)
  refine (of_factors («a»:=fun i => a (.inl i)) hr ?_).1
  intro i _
  refine ⟨_,(unit_factor B χ (b (.inl i))).neg,?_⟩
  rw [Function.comp_apply,ratio_factor B χ b]
  simp only [DiagonalRegular.rel,Function.comp_apply,hb,TensorProduct.tmul_add,
    TensorProduct.add_tmul,add_sub_add_left_eq_sub]

theorem full_parameter {f h : S} (H : SupportPair f h) (n : ℕ) :
    IsWeaklyRegular (Full B) [(fl f)^n,(fl h)^n] := by
  let := flat_full B
  have he := (H.regular n).of_flat («S» := Full B)
  simp only [List.map_cons,List.map_nil,map_pow] at he
  exact he

end PlaneDiagonal
end
