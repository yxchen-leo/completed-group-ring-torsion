module

public import PrimitiveDirections

/-!
Two facts on the punctured special fiber. If a coordinate stays
nonzero, projection is injective on series expanded along that axis.
A prime containing a primitive line parameter equals its principal
ideal by Nakayama's lemma.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module CharacterJets
variable {k : Type} [Field k]
local notation "S" => MvPowerSeries Bool k

theorem prime_constant (P : Ideal S) [hp : P.IsPrime] {z : S} (hz : z ∈ P) :
    constantCoeff z = 0 := by
  by_contra h
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
    (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))

theorem corner_prime (P : Ideal S) [P.IsPrime] :
    P ≤ Ideal.span {X false,X true} := by
  intro z hz
  have he := (in_corner z).mp (prime_constant P hz)
  rwa [box,pow_one,pow_one] at he

def columns (i : Bool) : ℕ → Submodule k S
  | 0 => ⊤
  | n+1 => (Algebra.linearMap k S).range ⊔
    (columns i n).map (Algebra.lmul k S (X i))

theorem column_succ (i : Bool) (n : ℕ) {z : S} :
    z ∈ columns i (n+1) ↔ ∃ (a : k) (t : S), t ∈ columns i n ∧ z = C a + X i * t := by
  rw [columns,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨a,s,hs,rfl⟩
  rintro ⟨a,s,hs,rfl⟩
  exact ⟨_,⟨a,rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩

theorem column_injective (i : Bool) (P : Ideal S) [hp : P.IsPrime] (hi : X i ∉ P)
    {z : S} (hz : ∀ n, z ∈ columns i n) (h : z ∈ P) : z = 0 := by
  have he (n : ℕ) : ∀ y ∈ columns (k:=k) i n, y ∈ P → X i ^ n ∣ y := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy hP
      obtain ⟨a,t,ht,rfl⟩ := (column_succ i n).mp hy
      have ha := prime_constant P hP
      rw [map_add,map_mul,constantCoeff_X,constantCoeff_C,zero_mul,add_zero] at ha
      subst a
      rw [map_zero,zero_add] at hP ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih _ ht ((hp.mem_or_mem hP).resolve_left hi))
  ext j
  exact (X_pow_dvd_iff.mp (he (j i + 1) z (hz _) h) j (by omega)).trans (map_zero _).symm

end PlaneDiagonal
namespace PlaneDiagonal
open MvPowerSeries Module CharacterJets

variable {p : ℕ} [Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)

theorem project_rows {n : ℕ} {u v g h e : A} {i : Bool}
    (he : Rows C (X i) u v n g h e) :
    residue p g ∈ columns i n := by
  induction n generalizing g h e with
  | zero => rw [columns]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨a,b,t,r,rfl,_,_,hs⟩ := he
    refine (column_succ i n).mpr ⟨PadicInt.toZMod a,residue p t,ih hs,?_⟩
    rw [map_add,map_mul,residue_X]
    exact congrArg (· + X i * residue p t) (map_C PadicInt.toZMod a)

theorem one_axis (i : Bool) (s : D) (n : ℕ) :
    residue p (unitSeries (s • coordAxis p i)) ∈ columns i n := by
  have he := rows (coordAxis p i) n s
  rw [unit_axis,add_sub_cancel_left] at he
  exact project_rows he

theorem graph_coord (i : Bool) (s : D) :
    X i ∈ Ideal.span {X (!i), special (graph i s)} := by
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (coord_in i s)
  have h := congrArg (residue p) he
  rw [map_add,map_mul,map_mul,residue_X,residue_X] at h
  exact Ideal.mem_span_pair.mpr ⟨_,_,h⟩

theorem graph_avoids {P : Ideal S} (hs : ∃ j : Bool, X j ∉ P) {i : Bool} {s : D}
    (h : special (graph i s) ∈ P) : X (!i) ∉ P := by
  intro hi
  have hj : X i ∈ P :=
    (show Ideal.span {X (!i),special (graph i s)} ≤ P from
      Ideal.span_le.mpr (by rintro _ (rfl|he); exact hi; rw [Set.mem_singleton_iff.mp he]; exact h)) (graph_coord i s)
  obtain ⟨j,hj'⟩ := hs
  cases i <;> cases j <;> first | exact hj' hi | exact hj' hj

theorem graph_prime {P : Ideal S} [hp : P.IsPrime]
    (hs : ∃ j : Bool, X j ∉ P) {i : Bool} {s : D}
    (h : special (graph i s) ∈ P) :
    P = Ideal.span {special (graph i s)} := by
  have hi := graph_avoids hs h
  let M := Ideal.span {(X (!i):S)}
  have hm : M ≤ (⊥ : Ideal S).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    apply IsLocalRing.le_maximalIdeal
    rw [ne_eq,show M = Ideal.span {(X (!i):S)} from rfl,Ideal.span_singleton_eq_top,isUnit_iff_constantCoeff,constantCoeff_X]
    exact not_isUnit_zero
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr h)
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hm
  have hk : P ≤ Ideal.span {X (!i),special (graph i s)} := by
    apply (corner_prime P).trans
    apply Ideal.span_le.mpr
    have h' := graph_coord i s
    have hx : X (!i) ∈ Ideal.span {X (!i), special (graph i s)} :=
      Ideal.subset_span (by simp)
    rintro _ (rfl|he)
    · cases i <;> assumption
    rw [Set.mem_singleton_iff.mp he]
    cases i <;> assumption
  intro z hz
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp (hk hz)
  have he := P.mul_mem_left b h
  have ha : a ∈ P := (hp.mem_or_mem ((P.add_mem_iff_left he).mp hz)).resolve_right hi
  rw [add_comm,mul_comm a]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩)
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) ha)

end PlaneDiagonal
end
