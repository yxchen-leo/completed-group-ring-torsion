module

public import RegularRatios
public import PrimeFlatness
public import KoszulBase

/-!
Two local calculations over a full tensor of domains over a field.
Outside a rank drop, low cycles clear after multiplication by a denominator.
At a prime over a line, the regular block survives every thickening.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence Algebra.TensorProduct PlaneKoszul SeriesLocal Module
open scoped TensorProduct nonZeroDivisors

variable {S R G I : Type} [CommRing S] [CommRing R] [Group G] [Fintype I]

theorem form_basis (a : I → R) (i : I) : form a (Pi.basisFun R I i) = a i := by
  classical
  simp [form,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply]

def Clears (a : I → R) (M : Submonoid R) : Prop :=
  (form a).ker ≤ sat M (differential (form a)).range ∧
    (differential (form a)).ker ≤ sat M (third (form a))

theorem clear_unit (a : I → R) {M : Submonoid R} {i : I} (hi : a i ∈ M) :
    Clears a M := by
  let e := Pi.basisFun R I i
  constructor
  · intro u hu
    refine ⟨a i,hi,wed R e u,?_⟩
    rw [wedge,show form a u = 0 from hu,zero_smul,sub_zero,form_basis]
  intro w hw
  exact ⟨a i,hi,scalar_on_cycle _ hw ⟨e,form_basis a i⟩⟩

theorem clear_regular [LinearOrder I] (a : I → R) (P : Ideal R) [P.IsPrime]
    (h : IsWeaklyRegular (Localization.AtPrime P)
       (Finset.univ.toList.map (algebraMap R (Localization.AtPrime P) ∘ a))) :
    Clears a P.primeCompl := by
  let f := algebraMap R (Localization.AtPrime P)
  have he := exact_regular (d:=form (f ∘ a)) (Pi.basisFun _ I)
    Finset.univ.nodup_toList (by simp) (by rwa [show
      (form (f ∘ a)) ∘ (Pi.basisFun _ I) = f ∘ a from funext (form_basis _)])
  have hc := Chart.loc P.primeCompl (Localization.AtPrime P)
  constructor
  · intro z hz
    exact hc.cycles_one a he.1.le (by rintro t ht u; rw [Ideal.mem_bot.mp ht,zero_smul]; exact Submodule.zero_mem _) le_rfl (by rw [show form a z = 0 from hz,map_zero])
  intro z hz
  exact hc.cycles_two a he.2.le (by rintro t ht u; rw [Ideal.mem_bot.mp ht,zero_smul]; exact Submodule.zero_mem _) le_rfl (by
    rw [show differential (form a) z = 0 from hz,map_zero])

variable (k : Type) [Field k] [Algebra k S] [IsDomain S] (χ : G →* S) (v : I → G)
local notation "E" => S ⊗[k] S

def right (P : Ideal E) : Ideal S :=
  P.comap (includeRight : S →ₐ[k] E)

instance (P : Ideal E) [P.IsPrime] : (right k P).IsPrime :=
  Ideal.comap_isPrime _ _

theorem off_line [LinearOrder I] (P : Ideal E) [P.IsPrime]
    (h : AlgebraicIndependent k (χ ∘ v))
    (ht : Almost k (Ideal.Quotient.mk (right k P) ∘ χ ∘ v)) :
    Clears (ratio k χ ∘ v) P.primeCompl := by
  apply clear_regular
  refine regular_local k χ v (right k P).primeCompl (Localization.AtPrime (right k P)) _
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ P.primeCompl)) ?_
    (prime_flat _ _ h ht) Finset.univ.nodup_toList
  intro a ha
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mpr ha

def left (P : Ideal E) : Ideal S :=
  P.comap (includeLeft : S →ₐ[k] E)

instance (P : Ideal E) [P.IsPrime] : (left k P).IsPrime :=
  Ideal.comap_isPrime _ _

omit [IsDomain S] in
theorem equal_coords (P : Ideal E) {x : G} (h : ratio k χ x ∈ P) :
    Ideal.Quotient.mk P (χ x ⊗ₜ[k] (1:S)) = Ideal.Quotient.mk P ((1:S) ⊗ₜ[k] χ x) := by
  rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  have h' := P.mul_mem_right ((1:S) ⊗ₜ[k] χ x) h
  rw [ratio,sub_mul,tmul_mul_tmul,one_mul,mul_one,← map_mul,inv_mul_cancel,map_one] at h'
  exact h'

omit [IsDomain S] [Fintype I] in
theorem retained (P : Ideal E) (h : ∀ i, ratio k χ (v i) ∈ P)
    (ht : AlgebraicIndependent k (Ideal.Quotient.mk (left k P) ∘ χ ∘ v)) :
    AlgebraicIndependent k (Ideal.Quotient.mk (right k P) ∘ χ ∘ v) := by
  let f := Ideal.quotientMapₐ P (includeLeft : S →ₐ[k] E) (le_refl (left k P))
  let g := Ideal.quotientMapₐ P (includeRight : S →ₐ[k] E) (le_refl (right k P))
  have hi : Function.Injective f := by
    intro r s
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective s
    intro he
    apply Ideal.Quotient.eq.mpr
    change includeLeft (a-b) ∈ P
    rw [map_sub]
    exact Ideal.Quotient.eq.mp he
  have he : g ∘ (Ideal.Quotient.mk (right k P) ∘ χ ∘ v) =
      f ∘ (Ideal.Quotient.mk (left k P) ∘ χ ∘ v) :=
    funext fun i => (equal_coords k χ P (h i)).symm
  apply AlgebraicIndependent.of_comp g
  rw [he]
  exact ht.map hi.injOn

theorem clear_at [LinearOrder I] (P : Ideal E) [P.IsPrime]
    (h : AlgebraicIndependent k (χ ∘ v))
    (ht : Almost k (Ideal.Quotient.mk (left k P) ∘ χ ∘ v)) :
    Clears (ratio k χ ∘ v) P.primeCompl := by
  by_cases hx : ∀ i, ratio k χ (v i) ∈ P
  · apply off_line k χ v P h
    rcases ht with hi | ⟨j,hi⟩
    · exact .inl (retained k χ v P hx hi)
    exact .inr ⟨j,retained k χ (v ∘ Subtype.val) P (fun i => hx i) hi⟩
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact clear_unit _ (i:=i) hi

theorem left_regular (w : S) (hw : w ≠ 0) :
    IsSMulRegular E (w ⊗ₜ[k] (1:S)) :=
  (IsSMulRegular.of_ne_zero (M:=S) hw).of_flat

variable (P : Ideal (S ⊗[k] S)) [P.IsPrime] (w : S)
local notation "B" => S ⧸ Ideal.span (Singleton.singleton w)
local notation "pr" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton w))
local notation "A" => Localization.AtPrime P
local notation "g" => algebraMap (S ⊗[k] S) (Localization.AtPrime P)
local notation "u" => w ⊗ₜ[k] (1:S)

omit [Fintype I] in
theorem along_line [hp : (Ideal.span ({w} : Set S)).IsPrime]
    (hw : w ≠ 0) (hc : left k P = Ideal.span {w})
    (α : G) (ha : pr (χ α) = 1) (hne : χ α⁻¹ ≠ 1)
    (hi : AlgebraicIndependent k (pr ∘ χ ∘ v)) {l : List I} (hl : l.Nodup) (n : ℕ) :
    IsWeaklyRegular (A ⧸ Ideal.span {g (u^n)})
      ((l.map (g ∘ ratio k χ ∘ v) ++ [g (ratio k χ α)]).map
        (Ideal.Quotient.mk (Ideal.span {g (u^n)}))) := by
  have hj := hi.map (f:=IsScalarTower.toAlgHom k B (FractionRing B))
    (IsFractionRing.injective B (FractionRing B)).injOn
  have hf := full_flat _ hj (fun r hr => isUnit_iff_ne_zero.mpr (fun he => hr
    (hj (he.trans (map_zero _).symm))))
  have hh : Module.Flat E A := IsLocalization.flat _ P.primeCompl
  rw [map_pow]
  refine thick_quotient (IsSMulRegular.of_flat (left_regular k w hw)) ?_ n
  refine line_regular k χ v w α ha hne (B)⁰ (FractionRing B) g
    (RingHom.flat_algebraMap_iff.mpr hh) ?_ hf hl
  intro a hm
  apply (IsLocalization.AtPrime.isUnit_to_map_iff A P _).mpr
  intro he
  apply mem_nonZeroDivisors_iff_ne_zero.mp hm
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hc ▸ (show a ∈ left k P from he))

end DiagonalRegular
end
