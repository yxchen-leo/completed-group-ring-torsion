module

public import ExactAxes
public import ConnectingImage

/-!
The image of the connecting homomorphism in the full presentation.
Overlap numerators can be read in the smaller presentation since
the degree-one punctured cycles lift with prescribed differential.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul Support Module
variable {R S P V : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
  [AddCommGroup V] [Module S V]
local notation "L" => ⋀[R]^2 P
local notation "W" => ⋀[S]^2 V

namespace ComplexMap
variable {f : R →+* S} {d : P →ₗ[R] R} {δ : V →ₗ[S] S} (π : ComplexMap f d δ)


variable {F : Type} [AddCommGroup F] [Module R F] [Module S F]
  (h : ∀ (r : R) (z : F), r • z = f r • z)
  (s : ℕ → (⋀[S]^2 V) →ₗ[S] F)

def pullReading (i : ℕ) : (L) →ₗ[R] F where
  toFun w := s i (π.two.map w)
  map_add' a b := by rw [map_add,map_add]
  map_smul' r w := by
    change s i (π.two.map (r • w)) = r • s i (π.two.map w)
    rw [π.two.smul,map_smul,h]

variable {x y : R}

theorem read_projection (H : (low δ).Reading (f x) (f y) s) :
    (low d).Reading x y (π.pullReading h s) := by
  constructor
  · rintro i _ ⟨u,v,w,rfl⟩
    apply H.vanish
    refine ⟨π.two.map u,π.two.map v,⟨π.two.map w.val,π.preserves w.property⟩,?_⟩
    rw [map_add,map_sub,π.two.smul,π.two.smul,map_pow,map_pow]
    rfl
  intro i k w
  change s (i+k) (π.two.map ((x*y)^k • w)) = s i (π.two.map w)
  rw [π.two.smul,map_pow,map_mul,H.compatible]

include h in
theorem boundary_projection (H : π.Exact) (q : R)
    (hr : (low δ).Reading (f x) (f y) s)
    (M : Set F) (hs : Function.Surjective ((low d).openReduce x y q))
    (onto : ∀ z, ∃ i w, z = s i w)
    (he : ∀ i w, s i w ∈ M ↔ ∃ u v, (low δ).Cycle (f x^i) (f y^i) 0 u v w) :
    (low d).BoundaryImage x y q (fun i w => s i (π.two.map w)) M := by
  have hh := π.read_projection h s hr
  refine ⟨hh.delta q,hh.value q,fun z => ?_⟩
  rw [hh.image q hs z]
  constructor
  · rintro ⟨i,u,v,w,hw,rfl⟩
    have ht := π.send_cycle hw
    rw [map_pow,map_pow,map_zero] at ht
    exact ⟨_,(he i _).mpr ⟨_,_,ht⟩,rfl⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨i,w,rfl⟩ := onto a
  obtain ⟨u,v,hw⟩ := (he i w).mp ha
  obtain ⟨a,b,c,hc,_,_,hc'⟩ := H.lift_cycle (x^i) (y^i) 0 (u:=u) (v:=v) (w:=w)
    (by rw [map_pow,map_pow,map_zero];exact hw)
  exact ⟨i,a,b,c,hc,by rw [← hc'];rfl⟩

end ComplexMap
end SeriesLocal
end
