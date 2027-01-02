module

public import DegreeCharacters
public import SaturatedLattice
public import SeparatingDerivations
public import LogCoordinates

/-!
The logarithmic forms of an integral basis of the p-saturation
are independent. Lift coefficients from the prime subfield, take a
p-th root by separation, and read the coordinates of this root.
The nilpotent logarithmic identity extends this to perfect constants.
-/

@[expose] public section

noncomputable section
namespace CurveDescent
open Module

variable (p : ℕ) [hp : Fact p.Prime] {F : Type} [Field F] [CharP F p]

def value (y : Additive Fˣ) : F := y.toMul.val

theorem value_injective : Function.Injective (value (F := F)) :=
  fun _ _ he => Additive.toMul.injective (Units.ext he)

theorem value_ne_zero (y : Additive Fˣ) : value y ≠ 0 := y.toMul.ne_zero
theorem value_zero : value (0 : Additive Fˣ) = 1 := rfl
theorem value_add (x y : Additive Fˣ) : value (x+y) = value x * value y := rfl
theorem value_nsmul (n : ℕ) (x : Additive Fˣ) : value (n • x) = value x ^ n := by
  simp [value]

theorem no_torsion (n : ℕ) (x : Additive Fˣ) (h : (p^n) • x = 0) : x = 0 := by
  apply value_injective
  apply iterateFrobenius_inj F p n
  simp only [iterateFrobenius_def,← value_nsmul,h,smul_zero]

variable (C : Type) [Field C] [Algebra C F]

def logMap (p : ℕ) (C F : Type) [Field C] [Field F] [Algebra C F] :
    Additive Fˣ →+ (NilDer p C F → F) where
  toFun z := form p C (value z)
  map_zero' := by funext j; simp [form,value_zero]
  map_add' x y := by
    funext j
    simp only [form,value_add,Pi.add_apply,Derivation.leibniz,smul_eq_mul]
    have hx := value_ne_zero x
    have hy := value_ne_zero y
    field_simp
    ring

variable [CharP C p] [PerfectRing C p]

theorem log_kernel {x : Additive Fˣ} (h : logMap p C F x = 0) :
    ∃ y : Additive Fˣ, p • y = x := by
  have he : ∃ y, y ^ p = value x := by
    by_contra hn
    obtain ⟨d,hd⟩ := coordinate p C _ hn
    have hz : d.val (value x) / value x = 0 := congrFun h d
    rw [hd,one_div] at hz
    exact (inv_ne_zero (value_ne_zero x)) hz
  obtain ⟨y,hy⟩ := he
  have hn : y ≠ 0 := fun he => value_ne_zero x (by rw [← hy,he,zero_pow hp.out.ne_zero])
  refine ⟨Additive.ofMul (Units.mk0 y hn),value_injective ?_⟩
  rw [value_nsmul]
  exact hy

variable {J G : Type} [Fintype J] [AddCommGroup G]
  (φ : G →ₗ[ℤ] Additive Fˣ) (z : Basis J ℤ (saturate p φ))

theorem logs_prime : LinearIndependent (⊥ : Subfield C)
    (fun j => logMap p C F (z j).val) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  choose n hn using fun j => (mem_bot_iff_intCast p C).mp (c j).property
  have he (j) : (n j : (⊥ : Subfield C)) = c j := Subtype.ext (by simpa using hn j)
  let w := ∑ j, n j • z j
  have hz : logMap p C F w.val = 0 := by
    change logMap p C F ((saturate p φ).subtype w) = 0
    simp only [w,map_sum,map_zsmul,← he,Int.cast_smul_eq_zsmul] at hc ⊢
    exact hc
  obtain ⟨y,hy⟩ := log_kernel p C hz
  have hmem : p • y ∈ saturate p φ := hy.symm ▸ w.property
  let y' : saturate p φ := ⟨y,closed_saturation p φ hmem⟩
  have hew : p • y' = w := Subtype.ext hy
  have he' := congrArg (z.coord i) hew
  have ha : p • z.coord i y' = n i := by
    simpa [w,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using he'
  rw [← he]
  apply (CharP.intCast_eq_zero_iff _ p (n i)).mpr
  exact ⟨_,ha.symm.trans (nsmul_eq_mul ..)⟩

theorem logs_independent :
    LinearIndependent C (fun j => logMap p C F (z j).val) := by
  refine LogCoordinates.extend_log_forms p _ (logs_prime p C φ z)
    (fun j => value (z j).val) (fun j => value_ne_zero _) (fun d : NilDer p C F =>
      LinearMap.proj d) (fun d => d.val) (fun x hx => funext hx) (fun d => d.property) ?_
  exact fun _ _ => rfl

open IntermediateField
variable [Algebra (ZMod p) F] [Module.Free ℤ G]

omit [CharP F p] in
theorem infinite_order (hφ : Function.Injective φ) (g : G) (hg : g ≠ 0) :
    Transcendental (ZMod p) (value (φ g)) := by
  intro h
  let E := (ZMod p)⟮value (φ g)⟯
  let _ : Module.Finite (ZMod p) E := adjoin.finiteDimensional h.isIntegral
  let _ : Finite E := Module.finite_of_finite (ZMod p)
  let y : E := ⟨value (φ g),mem_adjoin_simple_self _ _⟩
  have hy : y ≠ 0 := fun he => value_ne_zero _ (congrArg Subtype.val he)
  obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite (Units.mk0 y hy)).exists_pow_eq_one
  have hm : value (φ g) ^ n = 1 := by
    have ht : y ^ n = 1 := by simpa using congrArg Units.val he
    exact congrArg Subtype.val ht
  have ht : (n:ℤ) • g = (0:G) := by
    apply hφ
    apply value_injective
    rw [map_zero,value_zero,natCast_zsmul,map_nsmul,value_nsmul,hm]
  exact (smul_ne_zero (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0) hg) ht

theorem saturation_free [Module.Finite ℤ G] [Algebra.EssFiniteType (ZMod p) F]
    (hφ : Function.Injective φ) :
    Module.Finite ℤ (saturate p φ) ∧ Module.Free ℤ (saturate p φ) := by
  refine finite_saturation p φ (no_torsion p) ?_
  exact fun g hg => separate (ZMod p) _ (infinite_order p φ hφ g hg)

end CurveDescent
end
