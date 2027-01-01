module

public import ExteriorLines

/-!
The two-axis wedge expansion and a simultaneous diagonalization of all finite
families of disjoint three-coordinate blocks over the p-adic integers.
-/

@[expose] public section

namespace PairFactors
open AddCommGroup
variable {ι : Type} (p : ℕ) [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "T" => (D × D × D)

/-- The coordinates are ZZ, ZU, UZ after the horizontal UU relation. -/
noncomputable def row (a b : ℕ) : T :=
  ((p:D)^a * (p:D)^b, -(p:D)^a, -(p:D)^b)

noncomputable def primitive (a b : ℕ) : T :=
  ((p:D)^(max a b), -(p:D)^(a-min a b), -(p:D)^(b-min a b))

theorem factor (a b : ℕ) :
    (p:D)^min a b • primitive p a b = row p a b := by
  simp only [primitive,row,Prod.smul_mk,smul_eq_mul,mul_neg,← pow_add,
    Nat.add_sub_of_le (min_le_left a b),Nat.add_sub_of_le (min_le_right a b),
    min_add_max]

noncomputable def place (a b : ι → ℕ) : (ι → D) →ₗ[D] (ι → T) where
  toFun x i := x i • primitive p (a i) (b i)
  map_add' x y := by ext i <;> simp [add_smul]
  map_smul' c x := by ext i <;> simp [mul_smul]

noncomputable def selectCoord (a b : ι → ℕ) : (ι → T) →ₗ[D] (ι → D) where
  toFun x i := if a i ≤ b i then -(x i).2.1 else -(x i).2.2
  map_add' x y := by funext i; by_cases h : a i ≤ b i <;> simp [h,add_comm]
  map_smul' c x := by funext i; by_cases h : a i ≤ b i <;> simp [h]

theorem split (a b : ι → ℕ) (x : ι → D) :
    selectCoord p a b (place p a b x) = x := by
  funext i
  by_cases h : a i ≤ b i
  · simp [selectCoord,place,primitive,h]
  · simp [selectCoord,place,primitive,h,min_eq_right (le_of_not_ge h)]

noncomputable def blocks (a b : ι → ℕ) : (ι → D) →ₗ[D] (ι → T) where
  toFun x i := x i • row p (a i) (b i)
  map_add' x y := by ext i <;> simp [add_smul]
  map_smul' c x := by ext i <;> simp [mul_smul]

theorem normal (a b : ι → ℕ) (x : ι → D) :
    blocks p a b x = place p a b (fun i => (p:D)^min (a i) (b i) * x i) := by
  funext i
  change x i • row p (a i) (b i) = ((p:D)^min (a i) (b i) * x i) • primitive p (a i) (b i)
  rw [← factor,mul_comm,mul_smul]

noncomputable def reduce (a b : ι → ℕ) : (ι → D) →+ ((i : ι) → ZMod (p ^ min (a i) (b i))) where
  toFun x i := PadicInt.toZModPow _ (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' x y := by funext i; exact map_add _ _ _

theorem onto (a b : ι → ℕ) : Function.Surjective (reduce p a b) := by
  intro x
  refine ⟨fun i => ((x i).val : D),?_⟩
  funext i
  change PadicInt.toZModPow _ ((x i).val : D) = x i
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem kernel (a b : ι → ℕ) (x : ι → D) :
    place p a b x ∈ LinearMap.range (blocks p a b) ↔ reduce p a b x = 0 := by
  constructor
  · rintro ⟨y,hy⟩
    rw [normal] at hy
    have ht := congrArg (selectCoord p a b) hy
    rw [split,split] at ht
    funext i
    change PadicInt.toZModPow (min (a i) (b i)) (x i) = 0
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact ⟨y i,(congrFun ht i).symm⟩
  intro he
  have h (i) : ∃ y, x i = (p:D)^min (a i) (b i) * y := by
    rw [← dvd_def,← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow]
    exact RingHom.mem_ker.mpr (congrFun he i)
  choose y hy using h
  exact ⟨y,by rw [normal,← funext hy]⟩

theorem saturation (a b : ι → ℕ) (z : ι → T) (n : ℕ) (hn : 0 < n)
    (h : n • z ∈ LinearMap.range (blocks p a b)) :
    place p a b (selectCoord p a b z) = z := by
  obtain ⟨y,hy⟩ := h
  rw [normal] at hy
  apply smul_right_injective (ι → T) (Nat.cast_ne_zero.mpr hn.ne' : (n:D) ≠ 0)
  change (n:D) • _ = (n:D) • _
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← map_nsmul,← map_nsmul,← hy,split]

/-- The finite product is the direct sum over pairs. Zero exponents
contribute a trivial factor, and tied exponents need no special case. -/
theorem elementary_divisors [Finite ι] (a b : ι → ℕ) :
    Nonempty (((i : ι) → ZMod (p ^ min (a i) (b i))) ≃+
      torsion ((ι → T) ⧸ LinearMap.range (blocks p a b))) := by
  let B := LinearMap.range (blocks p a b)
  let ψ := (B.mkQ.comp (place p a b)).toAddMonoidHom
  have hk (x) : ψ x = 0 ↔ reduce p a b x = 0 :=
    (Submodule.Quotient.mk_eq_zero B).trans (kernel p a b x)
  have hr (z) (hz : z ∈ torsion ((ι → T) ⧸ B)) : ∃ y, ψ y = z := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective B z
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion _).mp hz)
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] at he
    exact ⟨selectCoord p a b x,congrArg B.mkQ (saturation p a b x n hn he)⟩
  obtain ⟨e⟩ := PlaneSupport.identify _ (onto p a b) ψ hk hr
  have ht : torsion ((i : ι) → ZMod (p ^ min (a i) (b i))) = ⊤ :=
    top_unique fun x _ => (mem_torsion _).mpr (isOfFinAddOrder_of_finite _)
  rw [ht] at e
  exact ⟨AddSubgroup.topEquiv.symm.trans e⟩


variable {V : Type} [AddCommGroup V] [Module (PadicInt p) V]

noncomputable def wedge (x y : V) := exteriorPower.ιMulti D 2 ![x,y]

theorem wedge_left (a : D) (x y z : V) :
    wedge p (a • x - y) z = a • wedge p x z - wedge p y z := by
  let f := exteriorPower.ιMulti D 2 (M := V)
  have e (v : V) : Function.update ![x,z] 0 v = ![v,z] := by
    funext i; fin_cases i <;> simp
  simpa only [e,wedge,f,AlternatingMap.map_vecCons_smul] using
    f.map_update_sub ![x,z] 0 (a • x) y

theorem wedge_right (a : D) (x y z : V) :
    wedge p x (a • y - z) = a • wedge p x y - wedge p x z := by
  let f := exteriorPower.ιMulti D 2 (M := V)
  have e (v : V) : Function.update ![x,y] 1 v = ![x,v] := by
    funext i; fin_cases i <;> simp
  have h := f.map_update_sub ![x,y] 1 (a • y) z
  rw [f.map_update_smul] at h
  simpa only [e,wedge,f] using h

theorem wedge_row (a b : ℕ) (U V' Z Y : V) :
    wedge p ((p:D)^a • Z - U) ((p:D)^b • Y - V') - wedge p U V' =
      (row p a b).1 • wedge p Z Y + (row p a b).2.1 • wedge p Z V' +
        (row p a b).2.2 • wedge p U Y := by
  rw [wedge_left,wedge_right,wedge_right,smul_sub]
  dsimp only [row]
  erw [mul_smul,neg_smul ((p:D)^a) (wedge p Z V'),neg_smul ((p:D)^b) (wedge p U Y)]
  abel

end PairFactors
