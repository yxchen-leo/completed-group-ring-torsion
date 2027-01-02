module

public import KoszulHomology
public import FullControl

/-!
Eliminating two regular entries is a quasi-isomorphism in all degrees.
This applies after any flat base change, in particular a localization,
and directly to the polynomially balanced tensor in the standard axes.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal.Axes
open Module RingTheory.Sequence KoszulExterior PlaneDiagonal
variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I]
    (q : R →+* S) (a : Bool ⊕ I → R)

def Quasi : Prop :=
  let d := form a
  let t := form (data q a)
  ∀ n, Induces (cycles d n) (boundary d n).range (cycles t n)
    (boundary t n).range (KoszulExterior.drop q tail n)

theorem quasi (hr : IsWeaklyRegular R [a (.inl false),a (.inl true)])
    (ho : Function.Surjective q) (hz : ∀ i, q (a (.inl i)) = 0)
    (hq : ∀ z, q z = 0 → z ∈ Support.multiples R (a (.inl false)) (a (.inl true))) :
    Quasi q a := by
  intro n
  apply (fullSplit R I).projection q (form a) (form (data q a))
    (fun v => ((drop q a hz).chain v).symm) _ ho
  · rwa [single_form,single_form]
  · rwa [single_form,single_form]

def balanced : Ideal R := Ideal.span {a (.inl false),a (.inl true)}

theorem quotient_quasi (hr : IsWeaklyRegular R [a (.inl false),a (.inl true)]) :
    Quasi (Ideal.Quotient.mk (balanced a)) a := by
  refine quasi _ _ hr Ideal.Quotient.mk_surjective ?_ ?_
  · intro i
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by cases i <;> simp)
  intro z hz
  rw [Ideal.Quotient.eq_zero_iff_mem] at hz
  exact (Support.multiple_ideal z).mpr hz

theorem flat_quasi (hq : q.Flat) (hr : IsWeaklyRegular R [a (.inl false),a (.inl true)]) :
    Quasi (Ideal.Quotient.mk (balanced (q ∘ a))) (q ∘ a) :=
  quotient_quasi _ (DiagonalRegular.transfer _ hq hr)

end SeriesLocal.Axes
end

noncomputable section
namespace PlaneDiagonal
open DiagonalRegular SeriesLocal PlaneAlgebra MvPowerSeries
variable {B G I : Type} [CommRing B] [IsNoetherianRing B] [Group G] [Fintype I]
    (χ : G →* MvPowerSeries Bool B) (b : Bool ⊕ I → G)

theorem coordinate_quasi (hb : ∀ j, χ (b (.inl j)) = 1 + X j) :
    Axes.Quasi (project B) (ratio B χ ∘ b) :=
  Axes.quasi _ _ (project_regular B χ b hb) (project_onto B) (project_zero B χ b hb)
    (project_ker B χ b hb)

end PlaneDiagonal
end
