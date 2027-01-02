module

public import TransverseDenominator
public import IntegralNumerators
public import OpenFaces

/-!
From annihilated cycles to arbitrary classes in the actual localized
homology module. Use an integral divided boundary and one transverse power.
-/

@[expose] public section
noncomputable section
namespace SeriesLocal
open Support PlaneKoszul
variable {A R S I : Type} [CommRing A] [CommRing R] [CommRing S] [Fintype I]
  (a : I → R) (r : R →+* S)
local notation "K" => low (form (r ∘ a))

def specialization (v : I → R) (hv : form a v = 0) : (K).First :=
  Submodule.Quotient.mk ⟨(vectors r).map v,show form (r ∘ a) ((vectors r).map v) = 0
    from by rw [form_vectors,hv,map_zero]⟩

theorem specialization_smul (u : R) (v : I → R) (hv : form a v = 0) :
    r u • specialization a r v hv =
      specialization a r (u • v) (by rw [map_smul,hv,smul_zero]) := by
  unfold specialization
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext ((vectors r).smul u v).symm)

def GeneratedAt (P : Ideal A) (g : A →+* R) (x : A) (E : ℕ → Set (I → R)) : Prop :=
  ∀ (n : ℕ) (z : I → S), r (g x ^ n) • z ∈ (differential (form (r ∘ a))).range →
    ∃ s ∉ P, ∃ v ∈ numerators a (g x ^ n) (E n),
      r (g s) • z - (vectors r).map v ∈ (differential (form (r ∘ a))).range

variable [IsNoetherianRing A] {a r} {F : Points A} (P : F.set)
  (g : A →+* R) (x y : A) (E : ℕ → Set (I → R))
local notation "j" => RingHom.comp r g

theorem represent_stalk (ho : Function.Surjective r)
    (hy : y ∉ P.val) (hp : x ∈ P.val) (hx : ∀ Q : F.set, x ∈ Q.val → Q = P)
    (H : F.On (j) (K).First y) (hl : GeneratedAt a r P.val g x E)
    (z : F.Stalk (j) (K).First P) :
    ∃ (n k : ℕ) (v : I → R) (hv : form a v = 0),
      (∃ w ∈ square (Submodule.span R (E (n+1))), differential (form a) w = g x ^ (n+1) • v) ∧
      F.germ (j) (K).First P (specialization a r v hv) = (j) y ^ (k+1) • z := by
  let V (n : ℕ) : Set (K).First := {m | ∃ v ∈ numerators a (g x ^ n) (E n),
    ∃ hv : form a v = 0, m = specialization a r v hv}
  have hV : ∀ n u, u ∈ V n → ∀ c : S, c • u ∈ V n := by
    rintro n _ ⟨v,hv,hv',rfl⟩ c
    obtain ⟨d,rfl⟩ := ho c
    exact ⟨_,Submodule.smul_mem _ d hv,_,specialization_smul a r d v hv'⟩
  have hL : ∀ (n : ℕ) (m : (K).First), (j) x ^ n • m = 0 →
      ∃ s ∉ P.val, (j) s • m ∈ V n := by
    intro n m hm
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨s,hs,v,hv,he⟩ := hl n u.val (by rw [map_pow]; exact hm)
    refine ⟨s,hs,v,hv,hv.1,?_⟩
    unfold specialization
    rw [← sub_eq_zero,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    exact he
  obtain ⟨n,k,_,⟨v,hv,hc,rfl⟩,he⟩ := H.local_surjection hy hp hx z V hV hL
  exact ⟨n,k,v,hc,hv.2,he⟩

end SeriesLocal
end
