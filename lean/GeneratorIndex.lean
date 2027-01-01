module

public import TwoLifts
public import Mathlib.GroupTheory.Schreier

/-!
# A uniform index bound for a finite family modulo a subgroup
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
variable {W : Type} [CommGroup W] {m : ℕ} [NeZero m] {ι : Type} [Fintype ι]

omit [NeZero m] in
theorem exponent_mod (x : W) (h : x^m = 1) (a : ℕ) : x^(a%m) = x^a :=
  (pow_mod_orderOf x (a%m)).symm.trans
    ((congrArg (x^·) (Nat.mod_mod_of_dvd a (orderOf_dvd_of_pow_eq_one h))).trans
      (pow_mod_orderOf _ _))

def from_cyclic (x : W) (h : x^m = 1) : Multiplicative (ZMod m) →* W where
  toFun i := x^i.toAdd.val
  map_one' := (congrArg (x^·) ZMod.val_zero).trans (pow_zero _)
  map_mul' i j := (congrArg (x^·) (ZMod.val_add i.toAdd j.toAdd)).trans
    ((exponent_mod x h _).trans (pow_add _ _ _))

def combine (f : ι → W) (h : ∀ i, f i ^m = 1) : (ι → Multiplicative (ZMod m)) →* W :=
  MonoidHom.mk' (fun a => ∏ i, from_cyclic (f i) (h i) (a i))
    (fun _ _ => by simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib])

theorem combine_range (f : ι → W) (h : ∀ i, f i ^m = 1) (i : ι) :
    f i ∈ (combine f h).range := by
  classical
  refine ⟨Pi.mulSingle i (Multiplicative.ofAdd (↑(1 : ℕ) : ZMod m)), ?_⟩
  rw [combine,MonoidHom.mk'_apply,Fintype.prod_eq_single i
    (fun j hj => by rw [Pi.mulSingle_eq_of_ne hj,map_one]),Pi.mulSingle_eq_same]
  exact (congrArg (f i ^ ·) (ZMod.val_natCast m 1)).trans
    ((exponent_mod _ (h i) 1).trans (pow_one _))

theorem combine_dvd (f : ι → W) (h : ∀ i, f i ^m = 1)
    (ha : Function.Surjective (combine f h)) : Nat.card W ∣ m ^ Fintype.card ι := by
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_multiplicative,
    ZMod.card] using Subgroup.card_dvd_of_surjective ha

theorem index_bound (H Δ : Subgroup W) (hH : H ≤ Δ) (f : ι → W)
    (hf : ∀ i, f i ∈ Δ) (he : ∀ i, f i ^m ∈ H)
    (hs : Δ ≤ H ⊔ Subgroup.closure (Set.range f)) :
    (H.subgroupOf Δ).index ∣ m ^ Fintype.card ι := by
  let Q := QuotientGroup.mk' (H.subgroupOf Δ)
  let F (i : ι) := Q ⟨f i,hf i⟩
  have hF (i : ι) : F i ^m = 1 := by
    rw [show F i = Q ⟨f i,hf i⟩ from rfl,← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (he i)
  let R := (combine F hF).range
  let K := (R.comap Q).map Δ.subtype
  have hHK : H ≤ K := fun x hx => Subgroup.mem_map.mpr
    ⟨⟨x,hH hx⟩,Subgroup.mem_comap.mpr (show Q ⟨x,hH hx⟩ ∈ R from
      (show Q ⟨x,hH hx⟩ = 1 from (QuotientGroup.eq_one_iff _).mpr hx).symm ▸ R.one_mem),rfl⟩
  have hΔK : Δ ≤ K := hs.trans (sup_le hHK ((Subgroup.closure_le K).mpr
    (fun x ⟨i,hi⟩ => Subgroup.mem_map.mpr ⟨⟨f i,hf i⟩,combine_range F hF i,hi⟩)))
  exact combine_dvd F hF fun y =>
    let ⟨a,ha⟩ := QuotientGroup.mk'_surjective (H.subgroupOf Δ) y
    let ⟨b,hb,e⟩ := Subgroup.mem_map.mp (hΔK a.property)
    let ⟨z,hz⟩ := Subgroup.mem_comap.mp hb
    ⟨z,hz.trans ((congrArg Q (Subtype.ext e)).trans ha)⟩

end

end TwoGenerators
