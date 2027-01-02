module

public import RegularCuts
public import FullPunctured
public import FullCoefficients

/-!
The transverse ratios on the full tensor, before elimination. The first
two cuts are any powers of p and of the left line parameter. The next
entries are the distinguished line ratio and the transverse ratios, in
that order. No primitivity of the distinguished line element is used.
-/

@[expose] public section

noncomputable section
namespace DiagonalRegular
open RingTheory.Sequence Algebra.TensorProduct MvPolynomial
open scoped TensorProduct nonZeroDivisors

variable {I G S R : Type} [CommRing S] [IsDomain S] [CommRing R] [Group G]
    (k : Type) [Field k] [Algebra k S]
    (χ : G →* S) (v : I → G) (w : S)
local notation "E" => S ⊗[k] S
local notation "B" => S ⧸ Ideal.span (Singleton.singleton w)
local notation "pr" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton w))
local notation "u" => w ⊗ₜ[k] (1:S)

theorem residue_block [hp : (Ideal.span ({w} : Set S)).IsPrime]
    (g : E →+* R) (hg : g.Flat)
    (hu : ∀ x : S, x ∉ Ideal.span {w} → IsUnit (g (x ⊗ₜ[k] (1:S))))
    (hw : w ≠ 0) (α : G) (ha : pr (χ α) = 1) (hne : χ α⁻¹ ≠ 1)
    (hi : AlgebraicIndependent k (pr ∘ χ ∘ v)) {l : List I} (hl : l.Nodup) :
    IsWeaklyRegular R (g (u) :: g (ratio k χ α) :: l.map (g ∘ ratio k χ ∘ v)) := by
  have hj := hi.map (f:=IsScalarTower.toAlgHom k B (FractionRing B))
    (IsFractionRing.injective B (FractionRing B)).injOn
  have hf := full_flat _ hj (fun r hr => isUnit_iff_ne_zero.mpr (fun he => hr
    (hj (he.trans (map_zero _).symm))))
  let : Algebra E R := g.toAlgebra
  let : Module.Flat E R := hg
  refine reduce_iff.mpr ⟨IsSMulRegular.of_flat (left_regular k w hw),?_⟩
  rw [List.map_cons,List.map_map]
  apply move_first _ _ _ hl
  intro z hz
  have hr := line_regular k χ v w α ha hne (B)⁰ (FractionRing B) g hg
    (fun a hm => hu a (mt Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hm))) hf hz
  rw [List.map_append,List.map_singleton,List.map_map] at hr
  exact hr

theorem line_cut [hp : (Ideal.span ({w} : Set S)).IsPrime]
    (g : E →+* R) (hg : g.Flat)
    (hu : ∀ x : S, x ∉ Ideal.span {w} → IsUnit (g (x ⊗ₜ[k] (1:S))))
    (hw : w ≠ 0) (α : G) (ha : w ∣ χ α - 1) {m : ℕ} (hm : χ α - 1 ∣ w^m)
    (hi : AlgebraicIndependent k (pr ∘ χ ∘ v)) {l : List I} (hl : l.Nodup) (n : ℕ) :
    IsWeaklyRegular R (g ((χ α - 1) ⊗ₜ[k] (1:S))^n ::
      g (ratio k χ α) :: l.map (g ∘ ratio k χ ∘ v)) := by
  have ha' : pr (χ α) = 1 := by
    rw [← sub_eq_zero,← map_one (pr),← map_sub,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ha
  have hn : χ α⁻¹ ≠ 1 := by
    intro hx
    have he := congrArg (χ α * ·) hx
    rw [← map_mul,mul_inv_cancel,map_one,mul_one] at he
    rw [← he,sub_self,zero_dvd_iff] at hm
    exact pow_ne_zero _ hw hm
  have h := residue_block k χ v w g hg hu hw α ha' hn hi hl
  have hd : g ((χ α-1) ⊗ₜ[k] (1:S)) ∣ (g (u))^m := by
    have hr := map_dvd (g.comp (includeLeft : S →ₐ[k] E).toRingHom) hm
    rw [map_pow] at hr
    exact hr
  exact (thicken (factor_first (thicken h m).1 hd) n).1

end DiagonalRegular
end

noncomputable section
namespace PlaneDiagonal
open DiagonalRegular RingTheory.Sequence RingBalance
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {R G I : Type} [CommRing R] [Group G]
    (χ : G →* MvPowerSeries Bool (PadicInt p)) (v : I → G)
    (w : MvPowerSeries Bool (ZMod p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "T" => Full (PadicInt p)
local notation "fl" => lft D A
local notation "pr" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton w))
local notation "χ₀" => reduced p χ
local notation "δ" => ratio D χ

def LineChart (p : ℕ) [Fact p.Prime] (w : MvPowerSeries Bool (ZMod p))
    (g : Full (PadicInt p) →+* R) : Prop :=
  g.Flat ∧ ∀ a, residue p a ∉ Ideal.span {w} → IsUnit (g (lft _ _ a))

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 550000

theorem precision_block [hP : (Ideal.span ({w} : Set S)).IsPrime]
    (g : T →+* R) (hg : LineChart p w g)
    (hw : w ≠ 0) (α : G) (ha : w ∣ χ₀ α - 1) {m : ℕ} (hm : χ₀ α - 1 ∣ w^m)
    (hi : AlgebraicIndependent k (pr ∘ χ₀ ∘ v)) {l : List I} (hl : l.Nodup) (a n : ℕ) :
    IsWeaklyRegular R ((p:R)^a :: g (fl (χ α - 1))^n :: g (δ α) :: l.map (g ∘ δ ∘ v)) := by
  obtain ⟨r,hr,ho,hk⟩ := reduce_full (PadicInt.toZMod (p:=p))
    (fun z => ⟨z.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩) p (residue_kernel p)
  obtain ⟨f,hf,hfg⟩ := reduce_flat r ho _ hk g hg.1
  have hunit (b : S) (hb : b ∉ Ideal.span {w}) :
      IsUnit (f (b ⊗ₜ[k] (1:S))) := by
    obtain ⟨x,rfl⟩ := residue_onto p b
    rw [show (residue p x) ⊗ₜ[k] (1:S) = r (fl x) from (hr.left x).symm]
    rw [hfg]
    exact (hg.2 _ hb).map _
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  have h := line_cut k (χ₀) v w f hf hunit hw α ha hm hi hl n
  let : Algebra T R := g.toAlgebra
  let : Module.Flat T R := hg.1
  have hreg : IsSMulRegular R (p:R) := by
    rw [← map_natCast g p]
    exact IsSMulRegular.of_flat («S»:=R) (full_regular (p:=p))
  suffices H : IsWeaklyRegular R (g (p:T) :: g (fl (χ α - 1))^n ::
      g (δ α) :: l.map (g ∘ δ ∘ v)) by
    rw [map_natCast] at H
    exact (thicken H a).1
  refine reduce_iff.mpr ⟨by rwa [map_natCast],?_⟩
  have hχ (b : G) : r (δ b) = ratio k (χ₀) b := hr.send_ratio χ b
  have hl' : r (fl (χ α - 1)) = (χ₀ α - 1) ⊗ₜ[k] (1:S) := by
    rw [hr.left,map_sub,map_one]
    rfl
  simp only [List.map_cons,List.map_map,map_pow,Function.comp_def,← hfg,hl',hχ]
  exact h

end PlaneDiagonal
end
