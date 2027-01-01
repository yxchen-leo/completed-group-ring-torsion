module

public import RingPresentations
public import AxisDifference
public import Mathlib.RingTheory.MvPowerSeries.Ideal

/-!
# Polynomial tensors and coefficient reduction
-/

@[expose] public section

namespace PlaneAlgebra
noncomputable section
open scoped TensorProduct
open AllOrders OMA.S_mo_300445
open RingBalance MvPowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {B T : Type} [CommRing B] [CommRing T]
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

theorem residue_onto (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) e) :=
  fun x => ⟨x.val,(map_natCast _ _).trans (ZMod.natCast_zmod_val x)⟩

theorem red_onto (e : ℕ) : Function.Surjective (red p e) :=
  fun f => ⟨(fun d => ((coeff d f).val : ℤ_[p])), MvPowerSeries.ext fun i =>
    (MvPowerSeries.coeff_map (PadicInt.toZModPow e) i _).trans
      ((map_natCast _ _).trans (ZMod.natCast_zmod_val _))⟩

theorem red_kernel (e : ℕ) :
    RingHom.ker (red p e) = Ideal.span ({((p^e : ℕ) : Integral p)} : Set (Integral p)) := by
  simp only [red,MvPowerSeries.ker_map_of_fg _ (Ideal.fg_of_isNoetherianRing _),
    PadicInt.ker_toZModPow,Ideal.map_span,Set.image_singleton,map_pow,map_natCast,Nat.cast_pow]

theorem map_poly (e : ℕ) (P : Poly p) :
    red p e (P : Integral p) =
      (MvPolynomial.map (PadicInt.toZModPow e) P : PS (Coeff p e)) :=
  MvPowerSeries.ext fun i => (MvPowerSeries.coeff_map _ _ _).trans
    ((congrArg (PadicInt.toZModPow e) (MvPolynomial.coeff_coe P i)).trans
      ((MvPolynomial.coeff_map _ _ _).symm.trans (MvPolynomial.coeff_coe _ _).symm))

def polys (B : Type) [CommRing B] : Set (PS B) :=
  Set.range (algebraMap (MvPolynomial Bool B) (PS B))

theorem polys_image (e : ℕ) : red p e '' polys ℤ_[p] = polys (Coeff p e) :=
  Set.ext fun _ => ⟨fun ⟨_,⟨P,eP⟩,he⟩ =>
    ⟨MvPolynomial.map (PadicInt.toZModPow e) P,(map_poly e P).symm.trans
    ((congrArg (red p e) eP).trans he)⟩,fun ⟨P,h⟩ =>
    (MvPolynomial.map_surjective _ (residue_onto p e) P).elim fun Q hQ =>
      ⟨_,⟨Q,rfl⟩,(map_poly e Q).trans
        ((congrArg (algebraMap (MvPolynomial Bool (Coeff p e)) (PS (Coeff p e))) hQ).trans h)⟩⟩

theorem polynomial_tensor (B : Type) [CommRing B] :
    Presents (first B Bool) (second B Bool) (polys B) :=
  canonical (MvPolynomial Bool B) (PS B)

theorem poly_reduce (e : ℕ) :
    ∃ f : (Both Bool ℤ_[p] ⧸ Ideal.span ({((p^e : ℕ) : Both Bool ℤ_[p])} : Set _)) ≃+*
        Both Bool (Coeff p e),
      (∀ x, f (Ideal.Quotient.mk _ (first ℤ_[p] Bool x)) = first (Coeff p e) Bool (red p e x)) ∧
      (∀ x, f (Ideal.Quotient.mk _ (second ℤ_[p] Bool x)) = second (Coeff p e) Bool (red p e x)) :=
  reduce_equiv (polynomial_tensor ℤ_[p]) (red_onto e) _ (red_kernel _) (a := first (Coeff p e) Bool)
    (b := second (Coeff p e) Bool) ((polys_image (p := p) e).symm ▸ polynomial_tensor _)

theorem on_polys (l r : PS B →+* T)
    (hc : ∀ b, l (C b) = r (C b)) (hx : ∀ s, l (X s) = r (X s)) :
    Agree l r (polys B) :=
  let c := algebraMap (MvPolynomial Bool B) (PS B)
  let h := MvPolynomial.ringHom_ext (f := l.comp c) (g := r.comp c)
    (fun b => (congrArg l (MvPolynomial.coe_C b)).trans
      ((hc b).trans (congrArg r (MvPolynomial.coe_C b).symm)))
    (fun s => (congrArg l (MvPolynomial.coe_X s)).trans
      ((hx s).trans (congrArg r (MvPolynomial.coe_X s).symm)))
  fun _ ⟨P,hP⟩ => hP ▸ DFunLike.congr_fun h P

def coordinates (B : Type) [CommRing B] : Set (PS B) :=
  Set.range (fun s => (1 + X s : PS B))

theorem axes_polys (l r : PS B →+* T) :
    Agree l r (polys B) ↔ Agree l r (Set.range C ∪ coordinates B) :=
  ⟨fun h _ hx => hx.elim
    (fun ⟨b,e⟩ => h _ ⟨MvPolynomial.C b,(MvPolynomial.coe_C b).trans e⟩)
    (fun ⟨s,e⟩ => h _ ⟨1 + MvPolynomial.X s,
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_one _)
        (MvPolynomial.coe_X s))).trans e⟩),
    fun h => on_polys _ _ (fun b => h _ (Or.inl (Set.mem_range_self b)))
      (fun s => add_left_cancel (a := (1:T))
        ((congrArg₂ (· + ·) (map_one l).symm rfl).trans
          ((map_add _ _ _).symm.trans ((h _ (Or.inr (Set.mem_range_self s))).trans
            ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_one r) rfl))))))⟩

variable {G : Type} [Group G] (χ : G →* PS B) (s : Set G)

def diff (g : G) : Both Bool B :=
  first B Bool (χ g) * second B Bool (χ g⁻¹) - 1

def equations : Ideal (Both Bool B) := Ideal.span (diff χ '' s)

abbrev Model := Both Bool B ⧸ equations χ s

def inL : PS B →+* Model χ s := (Ideal.Quotient.mk _).comp (first B Bool)
def inR : PS B →+* Model χ s := (Ideal.Quotient.mk _).comp (second B Bool)

theorem diff_identity (g : G) :
    diff χ g * second B Bool (χ g) = first B Bool (χ g) - second B Bool (χ g) := by
  rw [diff,sub_mul,one_mul,mul_assoc,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,mul_one]

theorem equation_present :
    Presents (A := PS B) (E := Model χ s) (inL χ s) (inR χ s) (polys B ∪ (χ '' s)) :=
  ⟨Generated.quotient (polynomial_tensor B).generates _,
    fun x hx => hx.elim
      (fun h => congrArg (Ideal.Quotient.mk _) ((polynomial_tensor B).same x h))
      (fun ⟨g,hg,e⟩ => e ▸ Ideal.Quotient.eq.mpr ((diff_identity χ g) ▸
        (Ideal.mul_mem_right _ (equations χ s) (Ideal.subset_span ⟨g,hg,rfl⟩)))),
    fun _ b h => ((polynomial_tensor B).lift _ _ (fun x hx => h x (Or.inl hx))).kill _
      fun f hf hg _ ⟨g,hg',e⟩ => e ▸
        (map_sub f _ _).trans ((congrArg₂ (· - ·)
          ((map_mul _ _ _).trans (congrArg₂ (· * ·)
            ((hf _).trans (h _ (Or.inr ⟨g,hg',rfl⟩))) (hg _))) (map_one _)).trans
          (sub_eq_zero.mpr ((map_mul b _ _).symm.trans
            ((congrArg b ((map_mul χ _ _).symm.trans
              ((congrArg χ (mul_inv_cancel g)).trans (map_one _)))).trans (map_one _)))))⟩

def reduction (p : ℕ) [Fact p.Prime] (e : ℕ) : Plane p →* Series p e :=
  (red p e).toMonoidHom.comp (charHom p)

theorem reduction_apply (e : ℕ) (g : Plane p) :
    reduction p e g = rho p e (ge g) := reduce_formal (ge g) e

theorem reduce_presentation (e : ℕ) (t : Set (Plane p)) :
    Presents (A := PS (Coeff p e)) (E := Model (reduction p e) t)
      (inL (reduction p e) t) (inR (reduction p e) t)
      (red p e '' (polys ℤ_[p] ∪ charHom p '' t)) := by
  rw [Set.image_union,polys_image,Set.image_image]
  exact equation_present (reduction p e) t

abbrev ModN (R : Type) [CommRing R] (n : ℕ) := R ⧸ Ideal.span ({(n : R)} : Set R)

/-- Passage to the ideal of equations commutes with reduction, including
the multiplication by both power series factors. -/
theorem model_reduce (e : ℕ) (t : Set (Plane p)) :
    ∃ f : ModN (Model (charHom p) t) (p^e) ≃+* Model (reduction p e) t,
      (∀ x, f (Ideal.Quotient.mk _ (inL (charHom p) t x)) =
        inL (reduction p e) t (red p e x)) ∧
      (∀ x, f (Ideal.Quotient.mk _ (inR (charHom p) t x)) =
        inR (reduction p e) t (red p e x)) :=
  reduce_equiv (A := Integral p) (E := Model (charHom p) t) (F := Model (reduction p e) t)
    (equation_present (charHom p) t) (red_onto e) _ (red_kernel _) (reduce_presentation e t)

end

end PlaneAlgebra
