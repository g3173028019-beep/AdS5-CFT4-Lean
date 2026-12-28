import AdS4CFT3.AngularCasimir
import AdS5CFT4.Protected.KKPolarizations

/-! # A literal highest-weight round-sphere wave
The SO(6) null polarization x₁+i x₂ has zero self-contraction.
Every power is an ambient harmonic homogeneous polynomial. Its restriction
to the real unit S⁵ is nonzero (it is one at the first axis); the actual
dimension-independent plane-rotation Casimir gives k(k+4), including the
+4 shift. Six internal gauge-theory scalar labels alone do not imply a sphere. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.S5
open MvPolynomial Finset
open AdS4CFT3.AngularCasimir (sphereCasimir flatLaplacian planeRotation)
open Polarization (Axis P radiusSq)
open scoped Classical

def lin : P := X 0 + C Complex.I * X 1
def highest (k : ℕ) : P := lin^k
def polar (i : Axis) : ℂ := if i=0 then 1 else if i=1 then Complex.I else 0

theorem lin_derivative (i : Axis) : pderiv i lin = C (polar i) := by
  fin_cases i <;> simp [lin,polar, pderiv_C_mul, pderiv_X,Pi.single_apply]

theorem null_polarization : ∑ i : Axis, (C (polar i):P)^2 = 0 := by
  norm_num [polar,Fin.sum_univ_succ, ←map_pow, Complex.I_sq]

theorem homogeneous (k : ℕ) : (highest k).IsHomogeneous k := by
  have hl : lin.IsHomogeneous 1 :=
    (isHomogeneous_X ℂ (0:Axis)).add (isHomogeneous_C_mul_X Complex.I (1:Axis))
  simpa [highest] using hl.pow k

private theorem first (i : Axis) (k : ℕ) : pderiv i (lin^(k+1)) =
    C ((k:ℂ)+1) * lin^k * C (polar i) := by
  rw [pderiv_pow,lin_derivative]
  simp

private theorem second (i : Axis) (k : ℕ) :
    pderiv i (pderiv i (lin^(k+2))) =
      (C ((k:ℂ)+2)*C ((k:ℂ)+1)*lin^k)*(C (polar i))^2 := by
  rw [first, pderiv_mul, pderiv_C, pderiv_C_mul, first]
  push_cast
  ring

theorem harmonic (k : ℕ) : flatLaplacian (highest k) = 0 := by
  match k with
  | 0 => simp [highest,flatLaplacian,pderiv_one]
  | 1 => simp [highest,flatLaplacian,lin_derivative,pderiv_C]
  | k+2 =>
    simp only [highest,flatLaplacian,second,←Finset.mul_sum,null_polarization,mul_zero]

/-- The sphere eigenvalue comes from the angular momentum differential operator
rather than from the postulated SYM scaling dimension. -/
theorem casimir (k : ℕ) : sphereCasimir (highest k) = (k:P)*((k:P)+4)*highest k := by
  rw [AdS4CFT3.AngularCasimir.sphereCasimir_harmonic_homogeneous k _ (harmonic k) (homogeneous k)]
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  ring

def UnitSphere := {v : Axis→ℝ // ∑ i, (v i)^2=1}
def restrict (p : P) (v : UnitSphere) : ℂ := eval (fun i => (v.val i:ℂ)) p
def north : UnitSphere := ⟨fun i => if i=0 then 1 else 0,by simp⟩

theorem north_value (k : ℕ) : restrict (highest k) north = 1 := by
  simp [restrict,highest,lin,north]

theorem physical_eigenmode (k : ℕ) :
    restrict (highest k) ≠ 0 ∧ ∀ v : UnitSphere,
    restrict (sphereCasimir (highest k)) v = (k:ℂ)*((k:ℂ)+4)*restrict (highest k) v := by
  constructor
  · intro h
    have h' := congrFun h north
    rw [north_value] at h'
    exact one_ne_zero h'
  · intro v
    simp [casimir,restrict]

end AdS5CFT4.Protected.KK.S5
#print axioms AdS5CFT4.Protected.KK.S5.harmonic
#print axioms AdS5CFT4.Protected.KK.S5.physical_eigenmode
