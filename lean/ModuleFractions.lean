module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
Common-denominator calculus on the three actual localized modules.
All identities allow zero divisors and torsion.
-/

@[expose] public section
noncomputable section
namespace Support.Charts
open LocalizedModule
variable {R P L : Type} [CommRing R] [AddCommGroup P] [AddCommGroup L]
    [Module R P] [Module R L] (x y : R)

abbrev Away (x : R) (P : Type) [AddCommGroup P] [Module R P] :=
  LocalizedModule (Submonoid.powers x) P

def base : P →ₗ[R] Away x P := mkLinearMap _ _
def frac (i : ℕ) : P →ₗ[R] Away x P := (divBy (Submonoid.pow x i)).comp (base x)

theorem cancel (i : ℕ) : IsSMulRegular (Away x P) (x^i) :=
  (show Function.LeftInverse (divBy (Submonoid.pow x i))
    ((x^i) • · : Away x P → Away x P) from divBy_mul_by _).injective

theorem clear (i : ℕ) (v : P) : (x^i) • frac x i v = base x v :=
  mul_by_divBy (Submonoid.pow x i) _

theorem represent (z : Away x P) : ∃ i v, z = frac x i v := by
  obtain ⟨⟨v,r,⟨i,rfl⟩⟩,he⟩ := IsLocalizedModule.surj (Submonoid.powers x)
    (mkLinearMap _ P) z
  exact ⟨i,v,cancel x i (he.trans (clear x i v).symm)⟩

theorem shift (i k : ℕ) (v : P) : frac x (i+k) (x^k • v) = frac x i v := by
  apply cancel x (i+k)
  dsimp only
  rw [clear,map_smul,add_comm,pow_add,mul_smul,clear]

theorem equal (i : ℕ) {v w : P} (he : frac x i v = frac x i w) :
    ∃ n : ℕ, ∀ k ≥ n, x^k • v = x^k • w := by
  have h : base x v = base x w := by rw [← clear x i,he,clear]
  obtain ⟨⟨c,⟨n,rfl⟩⟩,hc⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers x) (mkLinearMap _ P)).mp h
  refine ⟨n,fun k hk => ?_⟩
  rw [← Nat.sub_add_cancel hk,pow_add,mul_smul,mul_smul]
  exact congrArg (fun u : P => x^(k-n) • u) hc

def localMap (d : P →ₗ[R] L) : Away x P →ₗ[R] Away x L :=
  IsLocalizedModule.map (Submonoid.powers x) (mkLinearMap _ P) (mkLinearMap _ L) d

theorem local_frac (d : P →ₗ[R] L) (n : ℕ) (v : P) :
    localMap x d (frac x n v) = frac x n (d v) := by
  apply cancel x n
  dsimp only
  rw [← map_smul,clear,clear]
  exact IsLocalizedModule.map_apply (Submonoid.powers x) (mkLinearMap _ P)
    (mkLinearMap _ L) d v

variable {z : R}

theorem invert (e : x*y=z) (s : Submonoid.powers x) :
    IsUnit (algebraMap R (Module.End R (Away z P)) s.val) := by
  obtain ⟨_,n,rfl⟩ := s
  rw [map_pow]
  apply IsUnit.pow
  let f := algebraMap R (Module.End R (Away z P))
  have hu : IsUnit (f (x*y)) := by
    rw [e]
    exact IsLocalizedModule.map_units (S:=Submonoid.powers z) (mkLinearMap (Submonoid.powers z) P)
      ⟨z,Submonoid.mem_powers z⟩
  rw [map_mul] at hu
  exact (((Commute.all x y).map f).isUnit_mul_iff.mp hu).1

def restrict (e : x*y=z) : Away x P →ₗ[R] Away z P :=
  IsLocalizedModule.lift (Submonoid.powers x) (mkLinearMap _ P) (base z) (invert x y e)

theorem restrict_frac (e : x*y=z) (n : ℕ) (v : P) :
    restrict x y e (frac x n v) = frac z n (y^n • v) := by
  apply cancel z n
  dsimp only
  rw [clear,map_smul,← map_smul,show z^n = y^n*x^n by rw [← e,mul_pow,mul_comm],
    mul_smul,clear,map_smul]
  exact congrArg (fun t : Away z P => y^n • t)
    (IsLocalizedModule.lift_apply (Submonoid.powers x) (mkLinearMap _ P)
      (base z) (invert x y e) v)

theorem eventually_frac (u : Away x P) :
    ∃ i : ℕ, ∀ n ≥ i, ∃ a : P, u = frac x n a := by
  obtain ⟨i,v,rfl⟩ := represent x u
  refine ⟨i,fun n hn => ⟨x^(n-i) • v,?_⟩⟩
  have h := (shift x i (n-i) v).symm
  rwa [Nat.add_sub_of_le hn] at h

theorem common (u : Away x P) (v : Away y P) (w : Away (x*y) L) (j : ℕ) :
    ∃ n ≥ j, ∃ a b c, u = frac x n a ∧ v = frac y n b ∧ w = frac (x*y) n c := by
  obtain ⟨i,hi⟩ := eventually_frac x u
  obtain ⟨k,hk⟩ := eventually_frac y v
  obtain ⟨l,hl⟩ := eventually_frac (x*y) w
  let n := i+k+l+j
  obtain ⟨a,ha⟩ := hi n (by omega)
  obtain ⟨b,hb⟩ := hk n (by omega)
  obtain ⟨c,hc⟩ := hl n (by omega)
  exact ⟨n,by omega,a,b,c,ha,hb,hc⟩

end Support.Charts
end
