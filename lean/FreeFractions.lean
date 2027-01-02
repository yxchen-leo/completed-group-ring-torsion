module

public import CosetBasis
public import ReducedBasis
public import FractionReduction
public import PlaneFractions

/-!
A finite basis for a change of parameters gives the same decomposition
on the two-variable fraction quotient. This proves freeness even when
the determinant of the chosen pair is a nonunit.
-/

@[expose] public section
noncomputable section
namespace PrincipalParts
open Module PlaneDiagonal
variable {R S D I : Type} [CommRing R] [CommRing S] [CommRing D]
    [Algebra D R] [Algebra D S] [Fintype I] (q : R →ₐ[D] S) (b : I → S)
    (hb : Expansion q.toRingHom b) (x y : R)

def combine : (I → R) →ₗ[D] S where
  toFun c := ∑ i, q (c i) * b i
  map_add' c d := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply,map_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

include hb

def parts : (I → R) ≃ₗ[D] S := LinearEquiv.ofBijective (combine q b) hb

theorem parts_mul (r : R) (s : S) :
    (parts q b hb).symm (q r * s) = r • (parts q b hb).symm s := by
  obtain ⟨c,rfl⟩ := (parts q b hb).surjective s
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_eq]
  change q r * (∑ i, q (c i) * b i) = ∑ i, q ((r • c) i) * b i
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

def entry (i : I) : S →ₗ[D] R := (LinearMap.proj i).comp (parts q b hb).symm.toLinearMap

theorem entry_mul (i : I) (r : R) (s : S) :
    entry q b hb i (q r * s) = r * entry q b hb i s :=
  congrFun (parts_mul q b hb r s) i

theorem entry_basis [DecidableEq I] (i j : I) (r : R) :
    entry q b hb i (q r * b j) = if i = j then r else 0 := by
  have he : parts q b hb (Pi.single j r) = q r * b j := by
    change (∑ k, q ((Pi.single j r : I → R) k) * b k) = _
    rw [Finset.sum_eq_single j,Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,map_zero,zero_mul]
    simp
  change (parts q b hb).symm _ i = _
  rw [← he,LinearEquiv.symm_apply_apply,Pi.single_apply]

theorem combine_entry (s : S) : ∑ i, q (entry q b hb i s) * b i = s :=
  (parts q b hb).apply_symm_apply s

def entrySystem (i : I) : System (q x) (q y) (H x y) where
  f n := (atLevel x y n).toAddMonoidHom.comp (entry q b hb i).toAddMonoidHom
  grow n k a := by
    change atLevel _ _ _ (entry q b hb i _) = atLevel _ _ _ (entry q b hb i _)
    rw [← map_mul q,← map_pow,entry_mul,transition]
  vanish n a ha := by
    apply zero_of_num
    obtain ⟨u,v,rfl⟩ := ha
    change entry q b hb i _ ∈ _
    rw [map_add,smul_eq_mul,smul_eq_mul,← map_pow,← map_pow,entry_mul,entry_mul]
    exact ⟨_,_,rfl⟩

def splitEntry (i : I) : H (q x) (q y) →ₗ[D] H x y :=
  (entrySystem q b hb x y i).restrictLift D (by
    intro n r a
    change atLevel x y n (entry q b hb i (r • a)) = r • atLevel x y n (entry q b hb i a)
    rw [map_smul,LinearMap.map_smul_of_tower])

theorem split_entry (i : I) (n : ℕ) (s : S) :
    splitEntry q b hb x y i (atLevel (q x) (q y) n s) =
      atLevel x y n (entry q b hb i s) :=
  (entrySystem q b hb x y i).value_at _ _

theorem split_component [DecidableEq I] (i j : I) (v : H x y) :
    splitEntry q b hb x y i (b j • changeBase q x y v) = if i = j then v else 0 := by
  obtain ⟨n,r,rfl⟩ := represent x y v
  rw [changeBase_value,← map_smul,smul_eq_mul,mul_comm (b j) (q r),split_entry,entry_basis]
  split <;> simp

theorem split_bijective :
    Function.Bijective (LinearMap.pi (splitEntry q b hb x y)) := by
  classical
  let F := LinearMap.pi (splitEntry q b hb x y)
  let G : (I → H x y) → H (q x) (q y) := fun v => ∑ i, b i • changeBase q x y (v i)
  constructor
  · suffices Function.LeftInverse G F from this.injective
    intro z
    obtain ⟨n,r,rfl⟩ := represent _ _ z
    change (∑ i, b i • changeBase q x y (splitEntry q b hb x y i _)) = _
    simp only [split_entry,changeBase_value,← map_smul,smul_eq_mul,mul_comm (b _)]
    rw [← map_sum,combine_entry]
  intro v
  refine ⟨G v,funext fun i => ?_⟩
  change splitEntry q b hb x y i (∑ j, b j • changeBase q x y (v j)) = v i
  rw [map_sum]
  simp [split_component]

def splitFractions : H (q x) (q y) ≃ₗ[D] (I → H x y) :=
  LinearEquiv.ofBijective _ (split_bijective q b hb x y)

theorem free_of_expansion [Module.Free D (H x y)] : Module.Free D (H (q x) (q y)) :=
  Module.Free.of_equiv (splitFractions q b hb x y).symm

end PrincipalParts
end

noncomputable section
namespace PlaneDiagonal
open PrincipalParts MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {x y : PadicInt p × PadicInt p}
  (h : area x y ≠ 0)
local notation "D" => PadicInt p
local notation "ρ" a => PadicInt.toZModPow (p:=p) a
local notation "q" a => MvPowerSeries.map (σ:=Bool) (ρ a)

include h

theorem free_integral : Module.Free D (H (direction x) (direction y)) := by
  obtain ⟨I,_,b,f,hb,he⟩ := pair_expansion h
  have : Module.Free D (PrincipalParts.Plane D) := principal_free
  have ht := free_of_expansion f b hb (X false) (X true)
  rw [he false,he true] at ht
  exact ht

theorem free_finite (a : ℕ) :
    Module.Free (ZMod (p^a)) (H ((q a) (direction x)) ((q a) (direction y))) := by
  obtain ⟨I,_,b,f,hb,he⟩ := pair_expansion h
  obtain ⟨g,hg,ht⟩ := reduced_basis (ρ a) (onto_power p a) (p^a)
    (by rw [Nat.cast_pow,precision_kernel]) f b hb
  have : Module.Free (ZMod (p^a)) (PrincipalParts.Plane (ZMod (p^a))) := principal_free
  have hi := free_of_expansion g _ hg (X false) (X true)
  have hu (i : Bool) : g (X i) = (q a) (f (X i)) := by rw [← ht,map_X]
  rw [hu,hu,he false,he true] at hi
  exact hi

end PlaneDiagonal
end
