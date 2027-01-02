module

public import WedgePrefix

/-!
Exterior submodules spanned by an ordered subset of a basis. Coordinate
contraction reads the term containing the last vector. This gives a direct
sum calculation even over rings with zero divisors.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior.Rows
open Module
variable {R P I : Type} [CommRing R] [AddCommGroup P] [Module R P]
    (e : Basis I R P) (d : P →ₗ[R] R)
local notation "Λ" n:max => (⋀[R]^n P)

/-- The exterior powers of successive coordinate submodules, inside the
fixed ambient exterior powers. The factors are inserted in list order. -/
def parts : List I → (n : ℕ) → Submodule R (Λ n)
  | _, 0 => ⊤
  | [], _+1 => ⊥
  | i::s, n+1 => parts s (n+1) ⊔ (parts s n).map (prepend n (e i))

def space (s : List I) (n : ℕ) := parts e s.reverse n

theorem all_zero (s : List I) : space e s 0 = ⊤ := by simp [space,parts]

theorem initial (n : ℕ) : space e [] (n+1) = ⊥ := by simp [space,parts]

theorem extend (s : List I) (i : I) (n : ℕ) : space e (s++[i]) (n+1) =
    space e s (n+1) ⊔ (space e s n).map (prepend n (e i)) := by
  simp [space,parts]

theorem previous (s : List I) (i : I) (n : ℕ) :
    space e s n ≤ space e (s++[i]) n := by
  cases n with
  | zero => rw [all_zero,all_zero]
  | succ n => rw [extend]; exact le_sup_left

theorem split_last (s : List I) (i : I) (n : ℕ) {w : Λ (n+1)}
    (hw : w ∈ space e (s++[i]) (n+1)) :
    ∃ u ∈ space e s (n+1), ∃ v ∈ space e s n, w = u + prepend n (e i) v := by
  rw [extend] at hw
  obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨u,hu,v,hv,rfl⟩

theorem last_pre (s : List I) (i : I) (n : ℕ) {w : Λ n}
    (hw : w ∈ space e s n) : prepend n (e i) w ∈ space e (s++[i]) (n+1) := by
  rw [extend]
  exact (le_sup_right : (space e s n).map (prepend n (e i)) ≤ _) ⟨_,hw,rfl⟩

theorem supported (s : List I) (n : ℕ) {w : Λ (n+1)}
    (hw : w ∈ space e s (n+1)) : boundary d n w ∈ space e s n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [initial,Submodule.mem_bot] at hw
    rw [hw,map_zero]; exact Submodule.zero_mem _
  | append_singleton s i ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := split_last e s i n hw
    rw [map_add]
    refine Submodule.add_mem _ (previous e s i n (ih n hu)) ?_
    cases n with
    | zero => rw [all_zero]; trivial
    | succ m =>
      rw [prefix_rule]
      exact Submodule.sub_mem _ (previous e s i _ (Submodule.smul_mem _ _ hv))
        (last_pre e s i m (ih m hv))

theorem vanishes {s : List I} (h : ∀ i ∈ s, d (e i) = 0)
    (n : ℕ) {w : Λ (n+1)} (hw : w ∈ space e s (n+1)) : boundary d n w = 0 := by
  induction s using List.reverseRecOn generalizing n with
  | nil => rw [initial,Submodule.mem_bot] at hw; rw [hw,map_zero]
  | append_singleton s i ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := split_last e s i n hw
    have hl (j) (hj : j ∈ s) := h j (List.mem_append_left _ hj)
    have hi := h i (by simp)
    rw [map_add,ih hl n hu,zero_add]
    cases n with
    | zero => rw [initial_rule,hi,zero_smul]
    | succ m => rw [prefix_rule,hi,zero_smul,ih hl m hv,map_zero,sub_zero]

theorem read_last {s : List I} {i : I} (hi : i ∉ s) (n : ℕ)
    {w : Λ n} (hw : w ∈ space e s n) :
    boundary (e.coord i) n (prepend n (e i) w) = w := by
  classical
  have he : e.coord i (e i) = 1 := by rw [Basis.coord_apply,e.repr_self,Finsupp.single_eq_same]
  cases n with
  | zero => rw [initial_rule,he,one_smul]
  | succ n =>
    have hv := vanishes e (e.coord i) (s:=s) (fun j hj => by
      rw [Basis.coord_apply,e.repr_self,Finsupp.single_eq_of_ne (show i ≠ j by rintro rfl; exact hi hj)]) n hw
    rw [prefix_rule,he,hv,map_zero,one_smul,sub_zero]

theorem pre_in {s : List I} {i : I} (hi : i ∈ s) (n : ℕ)
    {w : Λ n} (hw : w ∈ space e s n) : prepend n (e i) w ∈ space e s (n+1) := by
  induction s using List.reverseRecOn generalizing n with
  | nil => simp at hi
  | append_singleton s j ih =>
    have hg (m) {z : Λ m} (hz : z ∈ space e s m) :
        prepend m (e i) z ∈ space e (s++[j]) (m+1) := by
      rcases List.mem_append.mp hi with h|h
      · exact previous e s j _ (ih h m hz)
      rw [List.mem_singleton.mp h]
      exact last_pre e s j m hz
    cases n with
    | zero => exact hg 0 (by rw [all_zero]; trivial)
    | succ n =>
      obtain ⟨u,hu,v,hv,rfl⟩ := split_last e s j _ hw
      rw [map_add]
      refine Submodule.add_mem _ (hg _ hu) ?_
      rcases List.mem_append.mp hi with h|h
      · rw [pre_swap]
        exact Submodule.neg_mem _ (last_pre e s j _ (ih h n hv))
      rw [List.mem_singleton.mp h,pre_self]
      exact Submodule.zero_mem _

theorem full {s : List I} (hs : ∀ i, i ∈ s) (n : ℕ) : space e s n = ⊤ := by
  induction n with
  | zero => exact all_zero _ _
  | succ n ih =>
    apply top_unique
    intro w hw
    clear hw
    induction w using pre_generators with
    | pre z v =>
      have hv : v ∈ space e s n := by rw [ih]; trivial
      have hz : z ∈ Submodule.span R (Set.range e) := by rw [e.span_eq]; trivial
      induction hz using Submodule.span_induction with
      | mem _ h => obtain ⟨i,rfl⟩ := h; exact pre_in e (hs i) n hv
      | zero => rw [pre_zero]; exact Submodule.zero_mem _
      | add u t hu ht ha hb => rw [pre_add]; exact Submodule.add_mem _ ha hb
      | smul r u _ hu => rw [pre_smul]; exact Submodule.smul_mem _ _ hu
    | zero => exact Submodule.zero_mem _
    | add w z hw hz => exact Submodule.add_mem _ hw hz
    | smul r w hw => exact Submodule.smul_mem _ _ hw

end KoszulExterior.Rows
end
