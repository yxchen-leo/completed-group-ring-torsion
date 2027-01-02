module

public import GraphCharacters
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
Restrict the characters to a single parameter. Independence over the
residue field survives this restriction on the horizontal axis. Once
the parameter is invertible every nonzero residue series is a unit.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open MvPowerSeries PlaneDiagonal
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
local notation "D" => PadicInt p
local notation "k" => ZMod p

def horizontal : Unit ↪ Bool := ⟨fun _ => false,fun _ _ _ => Subsingleton.elim _ _⟩

def symbol (p : ℕ) [Fact p.Prime] : Multiplicative (PadicInt p) →* MvPowerSeries Unit (PadicInt p) where
  toFun z := killCompl horizontal (unitSeries (z.toAdd • coordAxis p false))
  map_one' := by
    rw [toAdd_one,zero_smul,unit_zero,map_one]
  map_mul' a b := by
    rw [toAdd_mul,add_smul,unit_add,map_mul]

def modP (p : ℕ) [Fact p.Prime] := MvPowerSeries.map (σ:=Unit) (PadicInt.toZMod (p:=p))

def symbolMod (p : ℕ) [Fact p.Prime] := (modP p).toMonoidHom.comp (symbol p)

theorem symbol_generator :
    symbol p (Multiplicative.ofAdd (1:D)) = 1 + X () := by
  change killCompl horizontal (unitSeries ((1:D) • coordAxis p false)) = _
  rw [one_smul,unit_axis,map_add,map_one,show false = horizontal () from rfl,killCompl_X]

theorem symbolMod_generator :
    symbolMod p (Multiplicative.ofAdd (1:D)) = 1 + X () := by
  change modP p (symbol p _) = _
  rw [symbol_generator,modP,map_add,map_one,map_X]

theorem symbolMod_independent :
    LinearIndependent k (symbolMod p ∘ Multiplicative.ofAdd) := by
  let f := killCompl (R:=k) horizontal
  let : IsDomain (MvPowerSeries Unit k) := NoZeroDivisors.to_isDomain _
  have he : f (X false) = X () := killCompl_X (e:=horizontal) ()
  have hn : X false ∉ RingHom.ker f := by
    rw [RingHom.mem_ker,he]
    exact PowerSeries.X_ne_zero
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hi := axisUnit_independent (RingHom.ker f) false hn
  have hz := hi.map' (Ideal.kerLiftAlg f).toLinearMap
    (LinearMap.ker_eq_bot.mpr (Ideal.kerLiftAlg_injective f))
  convert hz using 1
  funext a
  change modP p (killCompl horizontal (unitSeries (a • coordAxis p false))) =
    Ideal.kerLiftAlg f (Ideal.Quotient.mk _ (axisUnit false (Multiplicative.ofAdd a)))
  rw [Ideal.kerLiftAlg_mk]
  change _ = killCompl horizontal (residue p (unitSeries (a • coordAxis p false)))
  apply MvPowerSeries.ext
  intro i
  rw [modP,coeff_map,coeff_killCompl,coeff_killCompl,residue,coeff_map]

theorem independent_symbol {a : I → D} (ha : LinearIndependent ℤ a) :
    AlgebraicIndependent k (symbolMod p ∘ Multiplicative.ofAdd ∘ a) :=
  independent_values (symbolMod p) symbolMod_independent ha

theorem units_away {F R : Type} [Field F] [CommRing R] (g : MvPowerSeries Unit F →+* R)
    (hg : IsUnit (g (X ()))) (f : MvPowerSeries Unit F) (hf : f ≠ 0) : IsUnit (g f) := by
  have hu : IsUnit (PowerSeries.divXPowOrder f) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hf))
  have he := congrArg g (PowerSeries.X_pow_order_mul_divXPowOrder (f:=f))
  rw [map_mul,map_pow] at he
  rw [← he]
  exact (hg.pow _).mul (hu.map g)

end CyclicKoszul
end
