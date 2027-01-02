module

public import PlaneTorsion

/-!
Saturation by nonzero p-adic scalars and the torsion of a quotient.
For finitely generated modules this torsion is finite and has bounded
p-power exponent.
-/

@[expose] public section

noncomputable section
namespace PlaneTorsion
open Module AddCommGroup
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [AddCommGroup E] [Module (PadicInt p) E]
local notation "D" => PadicInt p
local notation "K" => Padic p

theorem p_primary (x : E) : x ∈ tor D E ↔ ∃ k : ℕ, (p : D)^k • x = 0 := by
  constructor
  · intro hx
    obtain ⟨m,hm,h⟩ := (mem (A := D) x).mp hx
    have hn : (m : D) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have he : (m : D) • x = 0 := by rw [Nat.cast_smul_eq_nsmul,h]
    rw [PadicInt.unitCoeff_spec hn,mul_smul] at he
    exact ⟨_,(PadicInt.unitCoeff hn).isUnit.smul_eq_zero.mp he⟩
  rintro ⟨k,h⟩
  refine (mem x).mpr ⟨p^k,pow_pos hp.out.pos _,?_⟩
  rwa [← Nat.cast_smul_eq_nsmul D,Nat.cast_pow]

theorem bounded [Module.Finite D E] :
    ∃ a : ℕ, ∀ x : tor D E, (p : D)^a • x = 0 := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := D) (M := ↥(tor D E))
  choose k hk using fun i => (p_primary (v i).val).mp (v i).property
  let a := Finset.univ.sup k
  refine ⟨a,fun x => ?_⟩
  have hx : x ∈ Submodule.span D (Set.range v) := by rw [hv]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨c,hc⟩ := pow_dvd_pow (p : D) (show k i ≤ a from Finset.le_sup (f := k) (Finset.mem_univ i))
    apply Subtype.ext
    change (p : D)^a • (v i).val = 0
    rw [hc,mul_comm,mul_smul,hk,smul_zero]
  | zero => rw [smul_zero]
  | add x y _ _ hx hy => rw [smul_add,hx,hy,add_zero]
  | smul r y _ hy => rw [smul_comm,hy,smul_zero]

theorem finite_torsion [Module.Finite D E] : Finite ↥(tor D E) := by
  obtain ⟨a,ha⟩ := bounded (p := p) (E := E)
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := D) (M := ↥(tor D E))
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at hv
  let f := fun z : Fin n → ZMod (p^a) => ∑ i, (↑(z i).val : D) • v i
  apply Finite.of_surjective f
  intro x
  obtain ⟨y,rfl⟩ := hv x
  refine ⟨fun i => PadicInt.toZModPow a (y i),?_⟩
  rw [Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => sub_eq_zero.mp ?_
  let z := PadicInt.toZModPow a (y i)
  have h : (↑z.val : D) - y i ∈ RingHom.ker (PadicInt.toZModPow a) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  obtain ⟨r,hr⟩ := h
  rw [← sub_smul,show (↑z.val : D) - y i = _ from hr,mul_comm,mul_smul,ha,smul_zero]

variable (C : Submodule (PadicInt p) E)

/-- Pull back the additive torsion of the quotient. -/
def sat : Submodule D E := (tor D (E ⧸ C)).comap C.mkQ

theorem mem_sat (x : E) : x ∈ sat C ↔ ∃ r : D, r ≠ 0 ∧ r • x ∈ C := by
  change C.mkQ x ∈ tor D (E ⧸ C) ↔ _
  rw [p_primary]
  have hn : (p : D) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨(p : D)^a,pow_ne_zero _ hn,(Submodule.Quotient.mk_eq_zero C).mp ?_⟩
    change C.mkQ _ = _
    rw [map_smul,ha]
  rintro ⟨r,hr,hx⟩
  have he : C.mkQ (r • x) = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hx
  rw [map_smul,PadicInt.unitCoeff_spec hr,mul_smul] at he
  exact ⟨_,(PadicInt.unitCoeff hr).isUnit.smul_eq_zero.mp he⟩

theorem le_sat : C ≤ sat C := fun x hx =>
  (mem_sat C x).mpr ⟨1,one_ne_zero,by rw [one_smul]; exact hx⟩

def satMap : sat C →ₗ[D] tor D (E ⧸ C) :=
  (C.mkQ.comp (sat C).subtype).codRestrict _ fun x => x.property

theorem sat_map_kernel : (satMap C).ker = C.comap (sat C).subtype := by
  ext x
  change satMap C x = 0 ↔ x.val ∈ C
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero C

theorem sat_map_onto : Function.Surjective (satMap C) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := C.mkQ_surjective y
  exact ⟨⟨x,hy⟩,rfl⟩

def sat_equiv :
    (sat C ⧸ C.comap (sat C).subtype) ≃ₗ[D] tor D (E ⧸ C) :=
  (Submodule.quotEquivOfEq _ _ (sat_map_kernel C).symm).trans
    ((satMap C).quotKerEquivOfSurjective (sat_map_onto C))


/-- In any embedding into a vector space over the fraction field the
saturation is precisely the inverse image of the rational span. -/
theorem sat_span {T : Type} [AddCommGroup T] [Module D T] [Module K T] [IsScalarTower D K T]
    (j : E →ₗ[D] T) (hj : Function.Injective j) (x : E) :
    x ∈ sat C ↔ j x ∈ Submodule.span K (j '' (C : Set E)) := by
  have hn := IsFractionRing.injective D K
  rw [mem_sat]
  constructor
  · rintro ⟨r,hr,hx⟩
    have h' : j (r • x) ∈ Submodule.span K (j '' (C : Set E)) :=
      Submodule.subset_span ⟨_,hx,rfl⟩
    rw [map_smul,← IsScalarTower.algebraMap_smul K r] at h'
    exact (Submodule.smul_mem_iff _ ((map_ne_zero_iff _ hn).mpr hr)).mp h'
  intro hx
  suffices hh : ∃ r : D, r ≠ 0 ∧ r • j x ∈ C.map j by
    obtain ⟨r,hr,z,hz,he⟩ := hh
    exact ⟨r,hr,hj (he.trans (map_smul j r x).symm) ▸ hz⟩
  generalize j x = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1,one_ne_zero,by rw [one_smul]; exact hy⟩
  | zero => exact ⟨1,one_ne_zero,by rw [smul_zero]; exact Submodule.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha,hy⟩ := hy
    obtain ⟨b,hb,hz⟩ := hz
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm a b y]
    exact (C.map j).add_mem ((C.map j).smul_mem b hy) ((C.map j).smul_mem a hz)
  | smul s y _ hy =>
    obtain ⟨a,ha,hy⟩ := hy
    obtain ⟨b,d,hd,rfl⟩ := IsFractionRing.div_surjective D s
    have hn' := nonZeroDivisors.ne_zero hd
    refine ⟨a*d,mul_ne_zero ha hn',?_⟩
    rw [mul_smul,← IsScalarTower.algebraMap_smul K d,smul_smul,
      mul_div_cancel₀ _ ((map_ne_zero_iff _ hn).mpr hn'),IsScalarTower.algebraMap_smul,
      smul_comm]
    exact (C.map j).smul_mem b hy

end PlaneTorsion
end
