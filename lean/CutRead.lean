module

public import FullLatticeComparison

/-!
Deleting the two basis coordinates and passing to the polynomial
tensor agrees with the lattice projection on the diagonal fraction.
The identity holds in every exterior degree, on all numerators.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Module PlaneAlgebra PrincipalParts KoszulExterior SeriesLocal PlaneKoszul
open scoped TensorProduct
attribute [local instance] axesOrder

theorem two_send {R S I : Type} [CommRing R] [CommRing S] (q : R →+* S)
    (w : ⋀[R]^2 (I → R)) :
    (wedges q).map w = send q 2 w := by
  induction w using PlaneKoszul.induction with
  | pure u v =>
    rw [wedge_map,wed,wed,send_pure]
    congr 1
    funext i
    fin_cases i <;> rfl
  | zero => simp
  | add u v hu hv => rw [map_add,hu,hv,map_add]
  | smul a v hv => rw [Extend.smul,hv,map_smulₛₗ]

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I]
  (b : Basis (Bool ⊕ I) ℤ G)
  {B : Type} [CommRing B] [Algebra (PadicInt p) (MvPowerSeries Bool B)]
local notation "D" => PadicInt p
local notation "T" => Full B
local notation "E" => Both Bool B
local notation "S" => MvPowerSeries Bool B
local notation "r" => Pi.basisFun D I
local notation "t" => Pi.basisFun T I
local notation "Q" => Pi.basisFun T (Bool ⊕ I)
local notation "L" => Basis.baseChange D b
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

theorem projected_basis {R : Type} [CommRing R] [Algebra (PadicInt p) R]
    (i : Bool ⊕ I) :
    ((r).constr D (Pi.basisFun R I)) (tail b p (L i)) =
      Axes.tail (Pi.basisFun R (Bool ⊕ I) i) := by
  classical
  rcases i with j|j
  · rw [tail_axis,map_zero]
    funext s
    simp [Axes.tail,Pi.basisFun_apply]
  have he : tail b p (L (.inr j)) = r j := by
    funext s
    rw [tail_entry,Basis.repr_self,Pi.basisFun_apply]
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  rw [he,Basis.constr_basis]
  funext s
  simp [Axes.tail,Pi.basisFun_apply,Pi.single_apply]

variable [LinearOrder I]
theorem cut_read (f h : S) (n k : ℕ) (w : ⋀[T]^n (Bool ⊕ I → T)) :
    readTop f h diagonalMap ((r).exteriorPower n) ((Pi.basisFun E I).exteriorPower n)
      k (send (project B) n (exteriorPower.map n Axes.tail w)) =
    onExterior f h n (tail b p) (readTop f h (fullMap B) ((L).exteriorPower n)
      ((Q).exteriorPower n) k w) := by
  let u := (r).constr D (t)
  have hh : ∀ i, Congruent f h (fullMap B) k (Axes.tail (Q i)) (u (tail b p (L i))) := by
    intro i
    rw [show u (tail b p (L i)) = _ from projected_basis b i]
    exact fun _ => rfl
  have ht := read_corrected n (r) (t) (L) (Q) (tail b p) u
    ((r).constr_basis D (t)) Axes.tail hh w
  refine Eq.trans ?_ ht
  rw [readTop_apply,readTop_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [send_repr]
  rfl

end PlaneDiagonal
end
