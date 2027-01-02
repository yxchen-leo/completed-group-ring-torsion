module

public import SupportSequence
public import MatrixCharts

/-!
Pass matrix maps to direct limits without choosing a monotone
sequence of target levels. The result has the prescribed value for
every allowable level and matrix.
-/

@[expose] public section

noncomputable section
namespace Support.Enlargement
open Module LinearMap
variable {R : Type} [CommRing R] {x y f h : R} (U : Enlargement x y f h)
  {M : ℕ → Type} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : ℕ → Type} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  {P : Type} [AddCommMonoid P] [Module R P]
  (step : ∀ i j : ℕ, i ≤ j → M i →ₗ[R] M j)
  (into : ∀ j : ℕ, N j →ₗ[R] P)
  (change : ∀ i j : ℕ, Change (x^i) (y^i) (f^j) (h^j) → M i →ₗ[R] N j)
  (same : ∀ i j e g z, change i j e z = change i j g z)
  (later : ∀ i j k (l : j ≤ k) e z, into k (change i k (e.trans (nextPair f h j k l)) z) =
    into j (change i j e z))
  (earlier : ∀ i j k (l : i ≤ j) e z, change j k e (step i j l z) =
    change i k ((nextPair x y i j l).trans e) z)

include same later in
theorem agree (i j k : ℕ)
    (e : Change (x^i) (y^i) (f^j) (h^j)) (g : Change (x^i) (y^i) (f^k) (h^k)) (z : M i) :
    into j (change i j e z) = into k (change i k g z) := by
  rw [← later i j (j+k) (Nat.le_add_right _ _) e,← later i k (j+k) (Nat.le_add_left _ _) g]
  exact congrArg _ (same _ _ _ _ _)

include U same later earlier in
theorem descend :
    ∃ t : Module.DirectLimit M step →ₗ[R] P,
      ∀ i j e z, t (Module.DirectLimit.of R ℕ M step i z) = into j (change i j e z) := by
  let a (i : ℕ) := (into (U.index i)).comp (change i (U.index i) (U.matrix i))
  have he (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j)) (z : M i) :
      a i z = into j (change i j e z) :=
    agree into change same later _ _ _ _ _ _
  have ha (i j : ℕ) (l : i ≤ j) (z : M i) : a j (step i j l z) = a i z := by
    rw [he j _ (U.matrix j),earlier,← he]
  exact ⟨Module.DirectLimit.lift R ℕ _ step a ha,fun i j e z =>
    (Module.DirectLimit.lift_of a ha z).trans (he i j e z)⟩

end Support.Enlargement
end

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable {f h : R}

theorem compose_enlarge {u v : R} (e : Change x y f h) (g : Change f h u v)
    (z : K.H x y) : K.enlarge g (K.enlarge e z) = K.enlarge (e.trans g) z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (K.transition g (K.transition e w)) =
    Submodule.Quotient.mk (K.transition (e.trans g) w)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext rfl (e.charts_comp g w.val.2)))

variable {x y}
theorem local_change (U : Enlargement x y f h) :
    ∃ t : K.LocalHomology x y →ₗ[R] K.LocalHomology f h,
      ∀ (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j)) (z : K.Level x y i),
        t (K.localAt x y i z) = K.localAt f h j (K.enlarge e z) := by
  refine U.descend (K.advance x y R) (K.localAt f h) (fun _ _ e => K.enlarge e)
    (fun i j e g z => K.same_supported x y f h i j e (U.middle i) g z) ?_ ?_
  · intro i j k l e z
    rw [← K.compose_enlarge]
    exact K.at_step f h j k l _
  exact fun i j k l e z => K.compose_enlarge _ _ _ _ _

end Support.Low
end
