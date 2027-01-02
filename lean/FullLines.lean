module

public import GroupWords
public import LineDivision

/-!
Low homology on the full tensor. Degree two is killed by a nonzero
series on the left. At a line, the divided wedges in an adapted basis
generate the first homology after localization.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open Module PlaneKoszul DiagonalRegular Algebra.TensorProduct
open scoped TensorProduct nonZeroDivisors

variable {I J K G S : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommGroup G]
  [CommRing S]

theorem under_line [IsNoetherianRing S] [IsLocalRing S] {P : Ideal S} [hp : P.IsPrime]
    {w : S} (h : P ≤ Ideal.span {w}) (hne : Ideal.span {w} ≠ ⊤) (hw : w ∉ P) :
    P = ⊥ := by
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {w}) P
    (IsNoetherian.noetherian _)
  · intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (h hx)
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton w))
      ((hp.mem_or_mem hx).resolve_left hw)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact IsLocalRing.le_maximalIdeal hne

variable (k : Type) [Field k] [Algebra k S] [IsDomain S]
  (χ : Multiplicative G →* S) (b : Basis J ℤ G)
local notation "E" => S ⊗[k] S
local notation "δ" => diff k χ
local notation "a" => diff k χ ∘ b
local notation "v" => Multiplicative.ofAdd ∘ b

theorem at_generic [LinearOrder J] (P : Ideal E) [P.IsPrime]
    (h : AlgebraicIndependent k (χ ∘ v)) (hg : left k P = ⊥) :
    Clears a P.primeCompl := by
  refine clear_at k χ v P h (.inl ?_)
  rw [hg]
  refine h.map (f:=Ideal.Quotient.mkₐ k ⊥) (Function.Injective.injOn ?_)
  intro x y hxy
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp hxy))

theorem generic_two [LinearOrder J] (h : AlgebraicIndependent k (χ ∘ v))
    {z : ⋀[E]^2 (J → E)} (hz : differential (form a) z = 0) :
    ∃ u : S, u ≠ 0 ∧ (u ⊗ₜ[k] (1:S)) • z ∈ third (form a) := by
  have hm : z ∈ sat (S⁰.map (includeLeft : S →ₐ[k] E)) (third (form a)) := by
    apply local_test
    intro P _ hP
    apply (at_generic k χ b P h ?_).2 hz
    exact bot_unique fun x hx => Ideal.mem_bot.mpr (by
      by_contra he
      exact Set.disjoint_left.mp hP hx ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr he,rfl⟩)
  obtain ⟨_,⟨u,hu,rfl⟩,hz'⟩ := hm
  exact ⟨u,mem_nonZeroDivisors_iff_ne_zero.mp hu,hz'⟩

variable (P : Ideal (S ⊗[k] S)) [P.IsPrime] (w : S)
  (c : Basis (I ⊕ Option K) ℤ G) (D : G → J → (S ⊗[k] S))
  (N : Submodule (S ⊗[k] S) (J → (S ⊗[k] S)))
local notation "pr" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton w))
local notation "α" => Multiplicative.ofAdd (c (Sum.inr none))
local notation "η" => Multiplicative.ofAdd ∘ c ∘ Sum.inl
local notation "u" => w ⊗ₜ[k] (1:S)

/-- Integral lifts will supply these divided boundaries, even at nonprimitive
intersections with the abstract group. -/
def Jets : Prop :=
  ∀ n : ℕ, ∃ t : K → E,
    (∀ i, u^n ∣ form a (frame c D t (.inr (some i)))) ∧
      ∀ i j, wed E (frame c D t (.inr (some i))) (frame c D t (.inr (some j))) ∈
        divisible a (u^n) N

open RingTheory.Sequence

theorem of_frame {R : Type} [CommRing R] {d : G → R} {F : G → J → R}
    {M : Submodule R (J → R)} (Q : Ideal R) [Q.IsPrime] (r : R) (n : ℕ)
    (hD : Words b d F) (hr : ∀ j, d (b j) ∈ Q)
    (t : K → R)
    (ht : ∀ i, r^n ∣ form (d ∘ b) (frame c F t (.inr (some i))))
    (hd : ∀ i j, wed R (frame c F t (.inr (some i))) (frame c F t (.inr (some j))) ∈
        divisible (d ∘ b) (r^n) M)
    (hreg : let g := algebraMap R (Localization.AtPrime Q)
            let q := Ideal.Quotient.mk (Ideal.span {g (r^n)})
            IsWeaklyRegular (Localization.AtPrime Q ⧸ Ideal.span {g (r^n)}) (((Finset.univ : Finset I).toList.map
              (fun i => g (d (c (.inl i)))) ++ [g (d (c (.inr none)))]).map q)) :
    ∃ (T : Type) (_ : CommRing T) (f : R →+* T) (Z : Submodule R (J → R)),
      Chart f Q.primeCompl (Ideal.span {r^n}) ∧ f (r^n) = 0 ∧
      square Z ≤ divisible (d ∘ b) (r^n) M ∧
      (differential (form (f ∘ d ∘ b))).ker ≤
        third (form (f ∘ d ∘ b)) ⊔ square ((vectors f).image Z) := by
  let g := algebraMap R (Localization.AtPrime Q)
  let q := Ideal.Quotient.mk (Ideal.span {g (r^n)})
  let f := q.comp g
  let Z := Submodule.span R (Set.range fun i => frame c F t (.inr (some i)))
  have hf : f (r^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨Localization.AtPrime Q ⧸ Ideal.span {g (r^n)},inferInstance,f,Z,?_,hf,?_,?_⟩
  · simpa only [bot_sup_eq] using
      (Chart.loc Q.primeCompl (Localization.AtPrime Q)).quotient (r^n)
  · apply sq_span
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hd i j
  · have hj : Q ≤ Ideal.comap f (⊥ : Ideal _).jacobson :=
      fun _ he => jac_local Q q Ideal.Quotient.mk_surjective he
    refine frame_classes b c (d ∘ b) f Q hj F (hD.first Q hr) t ?_ ?_
    · simp only [List.map_append,List.map_singleton,List.map_map] at hreg
      simp only [hD.eval]
      exact hreg
    · intro i
      obtain ⟨y,hy⟩ := ht i
      rw [hy,map_mul,hf,zero_mul]

theorem full_blocks (hD : Words b δ D) (hc : left k P = Ideal.span {w})
    (hr : ∀ j, δ (b j) ∈ P) (hw : w ≠ 0) (ha : pr (χ α) = 1)
    (hne : χ α⁻¹ ≠ 1) (hi : AlgebraicIndependent k (pr ∘ χ ∘ η))
    (hj : Jets k χ b w c D N) :
    LineBlocks a N P.primeCompl u := by
  intro n
  have hp : (Ideal.span ({w} : Set S)).IsPrime := hc ▸ inferInstanceAs (left k P).IsPrime
  obtain ⟨t,ht,hd⟩ := hj n
  refine ⟨n,le_rfl,of_frame b c P u n hD hr t ht hd ?_⟩
  exact along_line k χ η P w hw hc α ha hne hi Finset.univ.nodup_toList n

theorem full_line [LinearOrder J] [IsLocalRing S] [IsNoetherianRing S]
    (h : AlgebraicIndependent k (χ ∘ v)) (hD : Words b δ D)
    (hc : left k P = Ideal.span {w})
    (hw : w ≠ 0) (ha : pr (χ α) = 1)
    (hne : χ α⁻¹ ≠ 1) (hi : AlgebraicIndependent k (pr ∘ χ ∘ η))
    (hj : Jets k χ b w c D N)
    (hb : (differential (form a)).range ≤ N) :
    (form a).ker ≤ sat P.primeCompl N := by
  intro z hz
  by_cases hr : ∀ j, δ (b j) ∈ P
  · have hB := full_blocks k χ b P w c D N hD hc hr hw ha hne hi hj
    apply line_generation P u (IsSMulRegular.pi (fun _ => left_regular k w hw)) hb hB z
    intro Q _ hq hne'
    apply (at_generic k χ b Q h ?_).1 hz
    exact under_line (P:=left k Q) (w:=w) (hc ▸ (show left k Q ≤ left k P from
      fun _ hq' => hq hq')) (hc ▸ Ideal.IsPrime.ne_top (I:=left k P) inferInstance) hne'
  obtain ⟨i,hi'⟩ := not_forall.mp hr
  obtain ⟨r,hr',he⟩ := (clear_unit a (M:=P.primeCompl) (i:=i) hi').1 hz
  exact ⟨r,hr',hb he⟩

end SeriesLocal
end
