module

public import FullLines
public import PlaneReduction
public import LeadingRow
public import SupportBridge

/-!
The overlap condition for a genuine character group. A nonzero
series on the left kills a second cycle modulo boundaries on the special
fiber. Its first row suffices to remove the obstruction integrally.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul Module
open scoped Pointwise

variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [LinearOrder I]
  (a : I → R) (f : R →+* S) {p x y : R}
local notation "L" => ⋀[R]^2 (I → R)

theorem prime_descent (hf : Chart f ⊥ (Ideal.span {p})) {w : L}
    (hw : (wedges f).map w ∈ third (form (f ∘ a))) :
    ∃ q : third (form a), ∃ z : L, w = ↑q + p • z := by
  let N := third (form a) ⊔ p • (⊤ : Submodule R (L))
  have hw' : w ∈ sat ⊥ N := by
    apply hf.wedge_descent
    · intro t ht u
      obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp ht
      apply Submodule.mem_sup_right
      rw [mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    exact (wedges f).image_mono le_sup_left (third_image f a hw)
  rw [sat_bot] at hw'
  obtain ⟨v,hv,b,hb,he⟩ := Submodule.mem_sup.mp hw'
  obtain ⟨z,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
  exact ⟨⟨v,hv⟩,z,he.symm⟩

theorem prime_overlap (hf : Chart f ⊥ (Ideal.span {p})) (hp : f p = 0)
    (h : ∀ w, differential (form (f ∘ a)) w = 0 →
      ∃ (i j : ℕ) (r : R), (f x ^ i * f y ^ j - f y ^ (j+1) * f r) • w ∈
        third (form (f ∘ a))) :
    (low (form a)).GenericTwo x y p := by
  rintro w ⟨v,hv⟩
  change differential (form a) w = p • v at hv
  obtain ⟨i,j,r,ht⟩ := h ((wedges f).map w) (by
    rw [diff_wedges,hv,Extend.smul,hp,zero_smul])
  have he := prime_descent a f hf (w:=(x^i*y^j - y^(j+1)*r) • w) (by
    simp only [Extend.smul,map_sub,map_mul,map_pow]
    exact ht)
  obtain ⟨q,z,hz⟩ := he
  refine ⟨i,j,r,q,z,?_⟩
  rw [sub_eq_iff_eq_add.mp ((sub_smul (x^i*y^j) (y^(j+1)*r) w).symm.trans hz)]
  change (↑q:L) + p • z + _ = _ + (↑q:L) + p • z
  abel

end SeriesLocal

namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra SeriesLocal PlaneKoszul Module

variable {I G : Type} [AddCommGroup G] [Fintype I] (p : ℕ) [Fact p.Prime]
  (χ : Multiplicative G →* MvPowerSeries Bool (PadicInt p))
  (b : Basis (Bool ⊕ I) ℤ G)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "E" => Both Bool (PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "d" => form (tailRel (PadicInt p) χ (Multiplicative.ofAdd ∘ b))
local notation "X₀" => first (PadicInt p) Bool (X false)
local notation "Y₀" => first (PadicInt p) Bool (X true)

omit [Fintype I] in
theorem axis_reduced (hb : ∀ i, χ (v (.inl i)) = 1 + X i) (j : Bool) :
    reduced p χ (v (.inl j)) = 1 + X j := by
  rw [reduced_apply,hb,map_add,map_one,residue_X]

theorem overlap [LinearOrder I] (hb : ∀ i, χ (v (.inl i)) = 1 + X i)
    (hi : AlgebraicIndependent k (reduced p χ ∘ v)) :
    (low d).GenericTwo X₀ Y₀ (p:E) := by
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let : LinearOrder (Bool ⊕ I) := LinearOrder.lift' _ (Fintype.equivFin _).injective
  apply prime_overlap _ _ (modBoth_chart p) (modBoth_zero p)
  rw [modBoth_tail]
  intro w hw
  obtain ⟨s,hs,ht⟩ := project_two k (reduced p χ) v (axis_reduced p χ b hb)
    (fun _ h => generic_two k (reduced p χ) b hi h) hw
  obtain ⟨i,j,q,t,he⟩ := leading_term hs
  obtain ⟨r,hr⟩ := modBoth_onto p (first k Bool t)
  refine ⟨i,j,r,?_⟩
  rw [hr,modBoth_left,modBoth_left,residue_X,residue_X,← map_pow,← map_pow,← map_pow,
    ← map_mul,← map_mul,← map_sub,he,add_sub_cancel_right,map_mul]
  exact (mul_smul (first k Bool q) (first k Bool s) w).symm ▸
    Submodule.smul_mem _ (first k Bool q) ht

end PlaneDiagonal
end
