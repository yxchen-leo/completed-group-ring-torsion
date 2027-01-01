module

public import PolynomialTensor
public import ArbitraryOrder

/-!
# The ring of equations and the tensor over the ordinary group algebra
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
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
variable (Γ : Subgroup (Plane p))

def groupPolys : Set (Integral p) :=
  (iwasawa p).symm ⁻¹' Set.range (TensorBalance.incl ℤ_[p] Γ)

theorem scalar_in (b : ℤ_[p]) : C b ∈ groupPolys Γ :=
  ⟨algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] Γ) b,
    ((TensorBalance.incl ℤ_[p] Γ).commutes b).trans ((iwasawa p).symm.commutes b).symm⟩

theorem char_in {g : Plane p} (hg : g ∈ Γ) : char g ∈ groupPolys Γ :=
  ⟨MonoidAlgebra.of ℤ_[p] Γ ⟨g,hg⟩,
    (MonoidAlgebra.lift_of ((TensorBalance.elementHom ℤ_[p]).comp Γ.subtype) ⟨g,hg⟩).trans
      ((iwasawa p).symm_apply_apply (ge g)).symm⟩

theorem agree_group (l r : Integral p →+* T)
    (hc : ∀ b, l (C b) = r (C b)) (hg : ∀ g ∈ Γ, l (char g) = r (char g)) :
    Agree l r (groupPolys Γ) :=
  let f := (iwasawa p).toAlgHom.comp (TensorBalance.incl ℤ_[p] Γ)
  let h : ∀ x : MonoidAlgebra ℤ_[p] Γ, l (f x) = r (f x) :=
    fun x => MonoidAlgebra.induction_on (motive := fun z => l (f z) = r (f z)) x
      (fun g => (congrArg (fun u => l (iwasawa p u))
        (MonoidAlgebra.lift_of ((TensorBalance.elementHom ℤ_[p]).comp Γ.subtype) g)).trans
          ((hg _ g.property).trans (congrArg (fun u => r (iwasawa p u))
            (MonoidAlgebra.lift_of ((TensorBalance.elementHom ℤ_[p]).comp Γ.subtype) g).symm)))
      (fun x y hx hy => (map_add (l.comp f.toRingHom) x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add (r.comp f.toRingHom) x y).symm))
      (fun c y hy => by
        rw [map_smul,Algebra.smul_def,map_mul,map_mul,hy,show l (algebraMap ℤ_[p] (Integral p) c) =
          r (algebraMap ℤ_[p] (Integral p) c) from hc c])
  fun x ⟨a,ha⟩ =>
    let he : f a = x := (congrArg (iwasawa p) ha).trans ((iwasawa p).apply_symm_apply x)
    he ▸ h a

def basisWith (p : ℕ) [Fact p.Prime] (s : Set (Plane p)) :=
  Set.range (axis p) ∪ s

theorem char_closure (l r : Integral p →+* T) (s : Set (Plane p))
    (h : ∀ g ∈ s, l (char g) = r (char g)) (g : Plane p) (hg : g ∈ Subgroup.closure s) :
    l (char g) = r (char g) :=
  Subgroup.closure_induction (p := fun g _ => l (char g) = r (char g)) h
    ((map_one (l.toMonoidHom.comp (charHom p))).trans
      (map_one (r.toMonoidHom.comp (charHom p))).symm)
    (fun x y _ _ hx hy => (map_mul (l.toMonoidHom.comp (charHom p)) x y).trans
      ((congrArg₂ (· * ·) hx hy).trans (map_mul (r.toMonoidHom.comp (charHom p)) x y).symm))
    (fun x _ hx => same_inv (L := l.comp (iwasawa p).toRingEquiv.toRingHom)
      (R := r.comp (iwasawa p).toRingEquiv.toRingHom) (x := x) hx) hg

theorem agree_equations (l r : Integral p →+* T) (s : Set (Plane p))
    (hs : Subgroup.closure (basisWith p s) = Γ) :
    Agree l r (groupPolys Γ) ↔ Agree l r (polys ℤ_[p] ∪ charHom p '' s) :=
  let h₀ : basisWith p s ⊆ Γ := hs ▸ (Subgroup.subset_closure (k := basisWith p s))
  ⟨fun h z hz => hz.elim
    (fun hP => (axes_polys l r).mpr (fun x hx => hx.elim
      (fun ⟨b,e⟩ => e ▸ h _ (scalar_in Γ b))
      (fun ⟨i,e⟩ => (show char (axis p i) = x from (iwasawa_axis i).trans e) ▸
        h _ (char_in Γ (h₀ (Or.inl (Set.mem_range_self i)))))) z hP)
    (fun ⟨_x,hx,e⟩ => e ▸ h _ (char_in Γ (h₀ (Or.inr hx)))),
   fun h =>
     let hv := (axes_polys l r).mp (fun x hx => h x (Or.inl hx))
     agree_group Γ l r (fun _ => hv _ (Or.inl (Set.mem_range_self _)))
       (fun g hg => char_closure l r (basisWith p s) (fun x hx => hx.elim
         (fun ⟨i,e⟩ => e ▸ (show char (axis p i) = 1 + X i from iwasawa_axis i).symm ▸
           hv _ (Or.inr (Set.mem_range_self i)))
         (fun hx => h _ (Or.inr ⟨x,hx,rfl⟩))) g (hs.symm ▸ hg))⟩

def ringL : Integral p →+* M Γ :=
  (lft (MonoidAlgebra ℤ_[p] Γ) (Complete p)).comp (iwasawa p).symm.toRingEquiv.toRingHom

def ringR : Integral p →+* M Γ :=
  (rgt (MonoidAlgebra ℤ_[p] Γ) (Complete p)).comp (iwasawa p).symm.toRingEquiv.toRingHom

theorem literal : Presents (A := Integral p) (E := M Γ) (ringL Γ) (ringR Γ) (groupPolys Γ) :=
  (canonical (MonoidAlgebra ℤ_[p] Γ) (Complete p)).rename (iwasawa p).symm.toRingEquiv

theorem literal_equations (s : Set (Plane p))
    (hs : Subgroup.closure (basisWith p s) = Γ) :
    Presents (A := Integral p) (E := M Γ) (ringL Γ) (ringR Γ)
      (polys ℤ_[p] ∪ charHom p '' s) :=
  (literal Γ).change ((agree_equations Γ _ _ s hs).mp (literal Γ).same)
    (fun a b => (agree_equations Γ a b s hs).mpr)

theorem quotient_equations (s : Set (Plane p))
    (hs : Subgroup.closure (basisWith p s) = Γ) :
    ∃ f : M Γ ≃+* Model (charHom p) s,
      (∀ a, f (ringL Γ a) = inL (charHom p) s a) ∧
      (∀ a, f (ringR Γ a) = inR (charHom p) s a) :=
  (literal_equations Γ s hs).equiv (equation_present (charHom p) s)

theorem literal_reduce (s : Set (Plane p))
    (hs : Subgroup.closure (basisWith p s) = Γ) (e : ℕ) :
    ∃ f : ModN (M Γ) (p^e) ≃+* Model (reduction p e) s,
      (∀ x, f (Ideal.Quotient.mk _ (ringL Γ x)) = inL (reduction p e) s (red p e x)) ∧
      (∀ x, f (Ideal.Quotient.mk _ (ringR Γ x)) = inR (reduction p e) s (red p e x)) :=
  reduce_equiv (A := Integral p) (E := M Γ) (F := Model (reduction p e) s)
    (literal_equations Γ s hs) (red_onto e) _ (red_kernel _) (reduce_presentation e s)

end

end PlaneAlgebra
