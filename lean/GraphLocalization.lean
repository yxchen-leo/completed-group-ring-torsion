module

public import LineRegularity
public import GraphCharacters

/-!
A primitive graph gives a genuine point of the punctured special fiber.
We show directly that the transverse parameter avoids its radical and
construct the localization of the integral tensor on the left at that point.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime] (i : Bool) (s : PadicInt p)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "w" => special (graph i s)
local notation "h" => (X (!i) : S)

theorem graph_transverse :
    h ∉ (Ideal.span {w} : Ideal S).radical := by
  have ha : area (graph i s) (coordAxis p (!i)) ≠ 0 := by
    cases i <;> simp [area,graph,coordAxis]
  have hn : IsNilpotent (p : k) := ⟨1,by rw [pow_one,ZMod.natCast_self]⟩
  have hr := (reduced_pair PadicInt.toZMod ha hn).regular 1
  rw [pow_one,pow_one,axis_parameter] at hr
  change RingTheory.Sequence.IsWeaklyRegular S [w,residue p (X (!i))] at hr
  rw [residue_X] at hr
  have hc := ((DiagonalRegular.cancel_iff [w] h).mp hr).2
  rw [Ideal.ofList_singleton] at hc
  rintro ⟨n,he⟩
  induction n with
  | zero =>
    rw [pow_zero] at he
    have hu := isUnit_of_dvd_one (Ideal.mem_span_singleton.mp he)
    rw [isUnit_iff_constantCoeff,special,residue,constantCoeff_map,direction,map_sub,
      unit_const,map_one,sub_self,map_zero] at hu
    exact not_isUnit_zero hu
  | succ n ih => exact ih (hc _ (by rwa [← pow_succ']))

theorem graph_is_prime : (Ideal.span {w} : Ideal S).IsPrime := by
  by_contra hn
  apply graph_transverse i s
  rw [Ideal.radical_eq_sInf,Submodule.mem_sInf]
  rintro P ⟨hle,hP⟩
  by_contra h'
  have he := graph_prime ⟨!i,h'⟩ ((Ideal.span_singleton_le_iff_mem P).mp hle)
  exact hn (he ▸ hP)

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open RingBalance

variable {p : ℕ} [Fact p.Prime] (i : Bool) (s : PadicInt p)
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "T" => Full (PadicInt p)
local notation "w" => special (graph i s)

def leftPoint : Ideal A := (Ideal.span {w}).comap (residue p)

instance leftPoint_isPrime : (leftPoint i s).IsPrime := by
  let := graph_is_prime i s
  exact Ideal.comap_isPrime _ _

def denominators : Submonoid T :=
  (leftPoint i s).primeCompl.map (lft D A)

abbrev AtLine := Localization (denominators i s)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 125000
theorem local_chart : LineChart (R:=AtLine i s) p (w) (algebraMap T (AtLine i s)) := by
  constructor
  · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (denominators i s))
  intro a ha
  exact IsLocalization.map_units (AtLine i s)
    (⟨lft D A a,a,ha,rfl⟩ : denominators i s)

end PlaneDiagonal
end
