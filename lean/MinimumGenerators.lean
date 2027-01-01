module

public import CyclicTensor
public import FixedEnvelope

/-!
# Exact minimum number of generators

The group and topology are chosen before the exponent. For each order the
dense subgroup needs two generators, and the cyclic case has no torsion.
-/

@[expose] public section

namespace CyclicAmbient
open CompletedMaps
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 90000

theorem noncyclic {p a : ℕ} [hp : Fact p.Prime] (ha : 0 < a) {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hpro : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    (Γ : Subgroup G) (hd : Dense (Γ : Set G))
    (f : (ℕ →₀ ZMod (p^a)) →+ T ℤ_[p] Γ) (hf : Function.Injective f) :
    ∀ g : G, Γ ≠ Subgroup.zpowers g := by
  intro g he
  subst Γ
  have : IsAddTorsionFree (T ℤ_[p] (Subgroup.zpowers g)) := one_generator p hpro g hd
  have : Fact (1 < p^a) := ⟨one_lt_pow₀ hp.out.one_lt ha.ne'⟩
  let v : ℕ →₀ ZMod (p^a) := Finsupp.single 0 1
  have hv : (p^a) • v = 0 := by
    ext n
    simp [nsmul_eq_mul]
  have hz : f v = 0 := (nsmul_eq_zero_iff_right (pow_ne_zero a hp.out.ne_zero)).mp
    ((map_nsmul f _ _).symm.trans ((congrArg f hv).trans (map_zero f)))
  have hz' : v = 0 := hf (hz.trans (map_zero f).symm)
  exact one_ne_zero (by simpa [v] using DFunLike.congr_fun hz' 0 : (1 : ZMod (p^a)) = 0)

theorem minimum_two (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) ∧
      IsMulTorsionFree G ∧
      (∃ K : Subgroup G, IsOpen (K : Set G) ∧ K.FiniteIndex ∧ ∀ x y : K, x*y = y*x) ∧
      ∀ a : ℕ, 0 < a → ∃ Γ : Subgroup G, (∃ x y : G, Γ = Subgroup.closure {x,y}) ∧
        (∀ g : G, Γ ≠ Subgroup.zpowers g) ∧ Dense (Γ : Set G) ∧
        ∃ f : (ℕ →₀ ZMod (p^a)) →+ T ℤ_[p] Γ, Function.Injective f := by
  obtain ⟨G,ig,it,tg,cg,sg,dg,hp,ht,hv,hs⟩ := TwoGenerators.fixed_two p
  refine ⟨G,ig,it,tg,cg,sg,dg,hp,ht,hv,?_⟩
  intro a ha
  obtain ⟨Γ,hgen,hd,f,hf⟩ := hs a ha
  exact ⟨Γ,hgen,noncyclic ha hp Γ hd f hf,hd,f,hf⟩

end CyclicAmbient
