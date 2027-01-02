module

public import StalkRepresentatives
public import StalkDecomposition
public import ChartSpecialization

/-!
Before reduction the overlap is w/(xⁿ yᵏ). After reduction the resulting
punctured cycle has precisely the prescribed germ at one point, and zero
at every other point.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  {A : Type} [CommRing A] {K : Low R T P L Q} {S : Points A} {g : A →+* R} {x y : A}


variable [IsNoetherianRing A] (H : K.StalkData S g x y)

theorem one_point (p : S.set) (hy : y ∉ p.val)
    (hx : ∀ q : S.set, x ∈ q.val → q = p)
    (z : S.Stalk g K.First p) (n k : ℕ) (v : K.First)
    (t : K.HOne (g x) (g y) 0 (n+k))
    (hf : K.faces (g x) (g y) (n+k) t = (0,g y ^ n • v))
    (he : S.germ g K.First p v = g y ^ k • z) :
    let u := K.oneAt (g x) (g y) 0 (n+k) t
    H.germs u p = z ∧ ∀ q : S.set, q ≠ p → H.germs u q = 0 := by
  intro u
  constructor
  · apply S.cancel_power g p hy (n+k)
    dsimp only [u]
    rw [H.germs_at,(H.value_spec _ _ _).2,hf,map_smul,he,pow_add,mul_smul]
  intro q hq
  have h : x ∉ q.val := fun h' => hq (hx q h')
  apply S.cancel_power g q h (n+k)
  dsimp only [u]
  rw [H.germs_at,(H.value_spec _ _ _).1,hf,map_zero,smul_zero]

end Support.Low
end

noncomputable section
namespace SeriesLocal
open Support PlaneKoszul
variable {A R S I : Type} [CommRing A] [CommRing R] [CommRing S] [Fintype I]
  (a : I → R) (r : R →+* S)
local notation "K" => low (form (r ∘ a))
open KoszulExterior
local notation "C" => low (form a)

/-- Give the two fractions v/y^k and w/(x^n y^k) a common denominator. -/
def linePair (x y : R) (n k : ℕ) (v : I → R) (w : ⋀[R]^2 (I → R))
    (hv : form a v = 0) (hw : differential (form a) w = x^n • v) :
    (C).near x y 0 (n+k) :=
  ⟨(0, y^n • v, x^k • y^n • w),(Low.near_zero _ _ _ _ _).mpr (by
    change form a 0 = _ ∧ form a (y^n • v) = _ ∧ differential (form a) (x^k • y^n • w) = _
    simp only [map_zero,map_smul,hv,hw,smul_zero,sub_zero,true_and]
    rw [smul_comm (y^n) (x^n),← mul_smul,← pow_add,Nat.add_comm])⟩

def reducedPair {x y : R} {i : ℕ} (z : (C).near x y 0 i) :
    (K).near (r x) (r y) 0 i :=
  ⟨chartSend r z.val,by
    obtain ⟨w,hw⟩ := (Low.near_iff _ _ _ _ _ _).mp z.property
    rw [zero_smul] at hw
    refine (Low.near_iff _ _ _ _ _ _).mpr ⟨0,?_⟩
    have hd : ∀ u, r (form a u) = form (r ∘ a) (r ∘ u) := fun u => (form_vectors r a u).symm
    rw [chart_diff r hd,hw,zero_smul]
    simp [Function.comp_def]
    rfl⟩

theorem linePair_faces (x y : R) (n k : ℕ) (v : I → R) (w : ⋀[R]^2 (I → R))
    (hv : form a v = 0) (hw : differential (form a) w = x^n • v) :
    (K).faces (r x) (r y) (n+k) (Submodule.Quotient.mk
      (reducedPair a r (linePair a x y n k v w hv hw))) =
      (0,r y ^ n • specialization a r v hv) := by
  rw [Low.faces_mk]
  apply Prod.ext
  · dsimp only
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨0,?_⟩
    rw [map_zero]
    change (0 : I → S) = r ∘ (0 : I → R)
    exact funext fun _ => (map_zero _).symm
  · dsimp only
    unfold specialization
    rw [← Submodule.Quotient.mk_smul]
    apply congrArg
    apply Subtype.ext
    change (vectors r).map (y^n • v) = r y ^ n • (vectors r).map v
    rw [(vectors r).smul,map_pow]

variable {a r} [IsNoetherianRing A] {F : Points A} (P : F.set)
    (g : A →+* R) (x y : A)
local notation "j" => RingHom.comp r g

theorem linePair_germs (H : (K).StalkData F (j) x y)
    (hy : y ∉ P.val) (hx : ∀ Q : F.set, x ∈ Q.val → Q = P)
    (z : F.Stalk (j) (K).First P) (n k : ℕ) (v : I → R) (w : ⋀[R]^2 (I → R))
    (hv : form a v = 0) (hw : differential (form a) w = g x ^ n • v)
    (he : F.germ (j) (K).First P (specialization a r v hv) = (j) y ^ k • z) :
    let t := reducedPair a r (linePair a (g x) (g y) n k v w hv hw)
    let u := (K).oneAt ((j) x) ((j) y) 0 (n+k) (Submodule.Quotient.mk t)
    H.germs u P = z ∧ ∀ Q : F.set, Q ≠ P → H.germs u Q = 0 := by
  intro t u
  have hf : (K).faces ((j) x) ((j) y) (n+k) (Submodule.Quotient.mk t) =
      (0,(j) y ^ n • specialization a r v hv) := linePair_faces a r _ _ n k v w hv hw
  exact Low.one_point H P hy hx z n k _ _ hf he

end SeriesLocal
end
