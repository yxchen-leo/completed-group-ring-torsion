module

public import StalkPatching
public import Mathlib.Data.DFinsupp.Module

/-!
The localization at one element is the dependent direct sum of its stalks
on the open. We also give the maps for division by a power at a point.
-/

@[expose] public section
noncomputable section
namespace Support
variable {A R : Type} [CommRing A] [CommRing R]
namespace Points
variable [IsNoetherianRing A] {S : Points A} {g : A →+* R}
  {M : Type} [AddCommGroup M] [Module R M] {t : A}

abbrev SumAt (S : Points A) (g : A →+* R) (M : Type) [AddCommGroup M] [Module R M] :=
  Π₀ P : S.set, S.Stalk g M P

def collect (f : ∀ P : S.set, S.Stalk g M P) (hf : {P | f P ≠ 0}.Finite) :
    S.SumAt g M := by
  classical
  exact DFinsupp.mk' f (Trunc.mk ⟨hf.toFinset.val, fun P => by
    by_cases hh : f P = 0
    · exact Or.inr hh
    · exact Or.inl (Finset.mem_val.mpr (hf.mem_toFinset.mpr hh))⟩)

omit [IsNoetherianRing A] in
theorem sum_finite (v : S.SumAt g M) : {P | v P ≠ 0}.Finite := by
  classical
  exact v.support.finite_toSet.subset (fun _ hp => DFinsupp.mem_support_iff.mpr hp)

def dividePower (S : Points A) (g : A →+* R) (M : Type) [AddCommGroup M] [Module R M]
    (P : S.set) (ht : t ∉ P.val) (n : ℕ) :
    S.Stalk g M P ≃ₗ[R] S.Stalk g M P :=
  (LinearEquiv.ofBijective (LinearMap.lsmul R (S.Stalk g M P) (g t ^ n)) (by
    have h : t^n ∉ P.val := fun hh => ht ((S.prime _ P.property).mem_of_pow_mem n hh)
    rw [← map_pow]
    exact ⟨S.cancel g P h, S.divide g P h⟩)).symm

omit [IsNoetherianRing A] in
theorem cancel_power (S : Points A) (g : A →+* R) (P : S.set) (ht : t ∉ P.val) (n : ℕ) :
    Function.Injective (fun z : S.Stalk g M P => g t ^ n • z) :=
  (S.dividePower g M P ht n).symm.injective

omit [IsNoetherianRing A] in
theorem times_divide (S : Points A) (g : A →+* R) (P : S.set) (ht : t ∉ P.val)
    (n : ℕ) (z : S.Stalk g M P) : g t ^ n • S.dividePower g M P ht n z = z :=
  (S.dividePower g M P ht n).symm_apply_apply z

def On.allGerms (h : S.On g M t) (ht : ∀ P : S.set, t ∉ P.val) :
    M →ₗ[R] S.SumAt g M where
  toFun m := collect (fun P => S.germ g M P m) ((h.finite m).subset fun P hP => ⟨ht P,hP⟩)
  map_add' u v := DFinsupp.ext fun P => map_add (S.germ g M P) u v
  map_smul' r u := DFinsupp.ext fun P => map_smul (S.germ g M P) r u

theorem On.localizes (h : S.On g M t) (ht : ∀ P : S.set, t ∉ P.val) :
    IsLocalizedModule (Submonoid.powers (g t)) (h.allGerms ht) := by
  rw [isLocalizedModule_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun v : S.SumAt g M => g t ^ n • v)
    constructor
    · intro u v he
      exact DFinsupp.ext fun P => S.cancel_power g P (ht P) n (congrArg (fun z => z P) he)
    · intro z
      let f (P : S.set) := S.dividePower g M P (ht P) n (z P)
      have hf : {P | f P ≠ 0}.Finite := (sum_finite z).subset fun P hp he =>
        hp (by unfold f; rw [he, map_zero])
      exact ⟨collect f hf, DFinsupp.ext fun P => S.times_divide g P (ht P) n (z P)⟩
  · intro z
    obtain ⟨n,m,hm⟩ := h.patch z ((sum_finite z).subset (fun _ hP => hP.2))
    exact ⟨⟨m,⟨_,n,rfl⟩⟩, DFinsupp.ext fun P => (hm P (ht P)).symm⟩
  · intro u v he
    obtain ⟨n,hn⟩ := h.zero (u-v) (fun P _ => by
      rw [map_sub,sub_eq_zero]
      exact congrArg (fun z => z P) he)
    rw [smul_sub, sub_eq_zero] at hn
    exact ⟨⟨_,n,rfl⟩,hn⟩

def cut (S : Points A) (t : A) : Points A where
  set := {P | P ∈ S.set ∧ t ∉ P}
  prime _ hP := S.prime _ hP.1
  sep _ hP _ hQ := S.sep _ hP.1 _ hQ.1

/-- Direct-sum decomposition on a principal open, by the actual germ maps. -/
def On.principal (h : S.On g M t) :
    LocalizedModule (Submonoid.powers (g t)) M ≃ₗ[R] (S.cut t).SumAt g M :=
  let hu : (S.cut t).On g M t := fun P hp hn m hm => ⟨h P hp hn m hm,hn⟩
  let hv : ∀ P : (S.cut t).set, t ∉ P.val := fun P => P.property.2
  have := hu.localizes hv
  IsLocalizedModule.iso (Submonoid.powers (g t)) (hu.allGerms hv)

theorem On.principal_apply (h : S.On g M t) (m : M) (P : (S.cut t).set) :
    h.principal (LocalizedModule.mk m 1) P = (S.cut t).germ g M P m := by
  unfold On.principal
  rw [IsLocalizedModule.iso_mk_one]
  rfl

end Points
end Support
end
