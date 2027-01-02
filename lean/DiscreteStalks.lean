module

public import StalkSupport

/-!
Finite support of individual sections, detection of zero, and separation of stalks
on a principal open. No finite generation assumption on the module is used.
-/

@[expose] public section
noncomputable section
namespace Support
variable {A R : Type} [CommRing A] [CommRing R]
namespace Points
variable [IsNoetherianRing A] {S : Points A} {g : A →+* R}
  {M : Type} [AddCommGroup M] [Module R M] {t : A}

omit [IsNoetherianRing A] in
theorem On.minimal (h : S.On g M t) (m : M) (P : S.set) (ht : t ∉ P.val)
    (hm : S.germ g M P m ≠ 0) : P.val ∈ (annih g M m).minimalPrimes := by
  refine ⟨⟨S.prime _ P.property, (S.germ_ne g P m).mp hm⟩, ?_⟩
  intro Q hQ hle
  have hq := h Q hQ.1 (fun e => ht (hle e)) m hQ.2
  exact (S.sep Q hq _ P.property hle).ge

theorem On.finite (h : S.On g M t) (m : M) :
    {P : S.set | t ∉ P.val ∧ S.germ g M P m ≠ 0}.Finite := by
  have hf := (Ideal.finite_minimalPrimes_of_isNoetherianRing A (annih g M m)).preimage
    (Subtype.val_injective (p := fun Q => Q ∈ S.set)).injOn
  exact hf.subset fun P hp => h.minimal m P hp.1 hp.2

omit [IsNoetherianRing A] in
theorem On.zero (h : S.On g M t) (m : M)
    (hm : ∀ P : S.set, t ∉ P.val → S.germ g M P m = 0) :
    ∃ k : ℕ, g t ^ k • m = 0 := by
  have hr : t ∈ (annih g M m).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hp
    by_contra ht
    let Q : S.set := ⟨P, h P hp.2 ht m hp.1⟩
    exact (S.germ_ne g Q m).mpr hp.1 (hm Q ht)
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨k, by rw [← map_pow]; exact hk⟩

omit [IsNoetherianRing A] in
theorem separate {ι : Type} {T : Set ι} (hf : T.Finite)
    (P : Ideal A) (hp : P.IsPrime) (B : ι → Ideal A)
    (hne : ∀ i ∈ T, ¬ B i ≤ P) : ∃ c ∉ P, ∀ i ∈ T, c ∈ B i := by
  induction T, hf using Set.Finite.induction_on with
  | empty => exact ⟨1, hp.one_notMem, by simp⟩
  | @insert i T _ _ ih =>
    obtain ⟨c, hc, hc'⟩ := ih fun j hj => hne j (Set.mem_insert_of_mem i hj)
    have hh : ∃ r ∈ B i, r ∉ P := by
      by_contra! hn
      exact hne i (Set.mem_insert i _) fun _ a => hn _ a
    obtain ⟨r, hr, hr'⟩ := hh
    refine ⟨c*r, hp.mul_notMem hc hr', ?_⟩
    intro j hj
    rcases Set.mem_insert_iff.mp hj with rfl|he
    · exact Ideal.mul_mem_left _ _ hr
    · exact Ideal.mul_mem_right _ _ (hc' j he)

theorem On.torsion (h : S.On g M t) (m : M) (P : S.set) (ht : t ∉ P.val)
    {a : A} (ha : a ∈ P.val) : ∃ k : ℕ, g a ^ k • S.germ g M P m = 0 := by
  by_cases he : S.germ g M P m = 0
  · exact ⟨0, by rw [he, smul_zero]⟩
  let I := annih g M m
  have hP := h.minimal m P ht he
  obtain ⟨c, hc, hc'⟩ := separate
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing A I).sdiff (t := {P.val}))
    P.val (S.prime _ P.property) id (by
      intro Q hQ hle
      exact hQ.2 (le_antisymm hle (hP.2 hQ.1.1 hle)))
  have hr : c * a ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    by_cases hQP : Q = P.val
    · subst Q; exact Ideal.mul_mem_left _ _ ha
    · exact Ideal.mul_mem_right _ _ (hc' Q ⟨hQ, hQP⟩)
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr
  refine ⟨k, ?_⟩
  rw [← map_smul, S.germ_eq_zero]
  exact ⟨c^k, fun hu => hc ((S.prime _ P.property).mem_of_pow_mem k hu), by
    rw [← mul_smul, ← map_pow, ← map_mul, ← mul_pow]; exact hk⟩

theorem On.isolate (h : S.On g M t) (P : S.set) (m : M) :
    ∃ c ∉ P.val, ∀ Q : S.set, t ∉ Q.val → Q ≠ P → S.germ g M Q (g c • m) = 0 := by
  let B (Q : S.set) := annih g (S.Stalk g M Q) (S.germ g M Q m)
  have hh : ∀ Q ∈ {Q : S.set | t ∉ Q.val ∧ S.germ g M Q m ≠ 0} \ {P}, ¬ B Q ≤ P.val := by
    intro Q hQ hle
    apply hQ.2
    apply Subtype.ext
    apply S.sep _ Q.property _ P.property
    intro a ha
    obtain ⟨k, hk⟩ := h.torsion m Q hQ.1.1 ha
    exact (S.prime _ P.property).mem_of_pow_mem k (hle (show a^k ∈ B Q from by
      change g (a^k) • S.germ g M Q m = 0; rw [map_pow, hk]))
  obtain ⟨c, hc, hc'⟩ := separate ((h.finite m).sdiff (t := {P})) P.val (S.prime _ P.property) B hh
  refine ⟨c, hc, ?_⟩
  intro Q ht hQP
  rw [map_smul]
  by_cases he : S.germ g M Q m = 0
  · rw [he, smul_zero]
  · exact hc' Q ⟨⟨ht, he⟩, hQP⟩

end Points
end Support
end
