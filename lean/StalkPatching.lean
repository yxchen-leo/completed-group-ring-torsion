module

public import DiscreteStalks

/-!
A finite family of germs on a principal open has a common numerator and denominator.
-/

@[expose] public section
noncomputable section
namespace Support
variable {A R : Type} [CommRing A] [CommRing R]
namespace Points
variable [IsNoetherianRing A] {S : Points A} {g : A →+* R}
  {M : Type} [AddCommGroup M] [Module R M] {t : A}

theorem On.single (h : S.On g M t) (P : S.set) (z : S.Stalk g M P) :
    ∃ (k : ℕ) (v : M), S.germ g M P v = g t ^ k • z ∧
      ∀ Q : S.set, t ∉ Q.val → Q ≠ P → S.germ g M Q v = 0 := by
  obtain ⟨s, hs, m, hm⟩ := S.fraction g P z
  obtain ⟨c, hc, hc'⟩ := h.isolate P m
  let u := g c • m
  let I := annih g M u
  have hr : t ∈ (I ⊔ Ideal.span {c*s}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    by_contra hn
    have hle := (sup_le_iff.mp hQ.1).1
    let V : S.set := ⟨Q, h Q hQ.2 hn u hle⟩
    have hv : V = P := by
      by_contra ne
      exact (S.germ_ne g V u).mpr hle (hc' V hn ne)
    apply (S.prime _ P.property).mul_notMem hc hs
    rw [← hv]
    exact (sup_le_iff.mp hQ.1).2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr
  obtain ⟨b, hb, r, hr, he⟩ := Submodule.mem_sup.mp hk
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have hz : S.germ g M P u = g (c*s) • z := by
    rw [map_mul, mul_smul, hm]; exact map_smul _ _ _
  have h0 : g b • z = 0 := by
    apply S.cancel g P ((S.prime _ P.property).mul_notMem hc hs)
    dsimp only
    rw [smul_comm, ← hz, ← map_smul, show g b • u = 0 from hb, map_zero, smul_zero]
  refine ⟨k, g a • u, ?_, ?_⟩
  · rw [map_smul, hz, ← map_pow, ← he, map_add, add_smul, h0, zero_add,
      map_mul g a (c*s), mul_smul]
  · intro Q hu hQP
    rw [map_smul, show S.germ g M Q u = 0 from hc' Q hu hQP, smul_zero]

theorem On.patch (h : S.On g M t) (z : ∀ P : S.set, S.Stalk g M P)
    (hf : {P : S.set | t ∉ P.val ∧ z P ≠ 0}.Finite) :
    ∃ (k : ℕ) (v : M), ∀ P : S.set, t ∉ P.val → S.germ g M P v = g t ^ k • z P := by
  classical
  suffices ∀ T : Set S.set, T.Finite → (∀ P ∈ T, t ∉ P.val) →
      ∃ (k : ℕ) (v : M), ∀ P : S.set, t ∉ P.val →
        S.germ g M P v = if P ∈ T then g t ^ k • z P else 0 by
    obtain ⟨k, v, hv⟩ := this _ hf (fun _ hp => hp.1)
    refine ⟨k, v, fun P hp => (hv P hp).trans ?_⟩
    by_cases hz : z P = 0 <;> simp [hp, hz]
  intro T hT
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, 0, by simp⟩
  | @insert P T hP _ ih =>
    intro hs
    obtain ⟨k, u, hu⟩ := ih fun Q hQ => hs Q (Set.mem_insert_of_mem P hQ)
    obtain ⟨l, v, hv, hv'⟩ := h.single P (z P)
    refine ⟨k+l, g t ^ l • u + g t ^ k • v, ?_⟩
    intro Q hQ
    rw [map_add, map_smul, map_smul, hu Q hQ]
    by_cases he : Q = P
    · subst Q
      rw [ite_eq_right hP, smul_zero, zero_add, hv, ite_eq_left (Set.mem_insert P _), pow_add,
        mul_smul]
    · rw [hv' Q hQ he, smul_zero, add_zero]
      by_cases hq : Q ∈ T
      · rw [ite_eq_left hq, ite_eq_left (Set.mem_insert_of_mem P hq), add_comm k l, pow_add, mul_smul]
      · simp [he, hq]

end Points
end Support
end
