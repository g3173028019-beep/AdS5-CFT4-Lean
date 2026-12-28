import AdS5CFT4.Perturbative.QuarticMixing
import AdS5CFT4.Perturbative.CyclicBonds

/-! # Non-rational length-six planar gauge-theory spectrum

All three cyclic two-impurity words are evaluated using the adjacent-bond
operator extracted from the actual two-matrix one-loop differential operator.
A counterpropagating pair of XXX plane waves at zero total momentum obeys
z⁵=1 for length six after imposing the collision and periodicity conditions.
The resulting energy satisfies the characteristic quadratic computed from
the trace action. No completeness or all-loop Bethe ansatz is assumed. -/
namespace AdS5CFT4.Perturbative
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def six0 : Word := [false,false,true,true,true,true]
def six1 : Word := [false,true,false,true,true,true]
def six2 : Word := [false,true,true,false,true,true]

private theorem collision0 :
    (outSign [false,true,true,true] : Pol ι R) = obs six1 - obs six0 := by
  have h : (obs [true,false,false,true,true,true] : Pol ι R) = obs six0 :=
    obs_rotate [true] [false,false,true,true,true]
  simp [outSign,h,six1]

private theorem collision1 :
    (outSign [true,false,true,true] : Pol ι R) = obs six2 - obs six1 := by
  have h : (obs [true,false,true,false,true,true] : Pol ι R) = obs six1 :=
    obs_rotate [true] [false,true,false,true,true]
  simp [outSign,h,six2]

private theorem collision2 :
    (outSign [true,true,false,true] : Pol ι R) = obs six1 - obs six2 := by
  have h : (obs [false,true,true,true,false,true] : Pol ι R) = obs six1 :=
    obs_rotate [false,true,true,true] [false,true]
  have k : (obs [true,false,true,true,false,true] : Pol ι R) = obs six2 :=
    obs_rotate [true] [false,true,true,false,true]
  simp [outSign,h,k]

private theorem collision3 :
    (outSign [true,true,true,false] : Pol ι R) = obs six0 - obs six1 := by
  have h : (obs [false,true,true,true,true,false] : Pol ι R) = obs six0 :=
    obs_rotate [false,true,true,true,true] [false]
  have k : (obs [true,false,true,true,true,false] : Pol ι R) = obs six1 :=
    obs_rotate [true,false,true,true,true] [false]
  simp [outSign,h,k]

theorem six_action :
    (planarH six0 : Pol ι R) = 2*obs six0 - 2*obs six1 ∧
    (planarH six1 : Pol ι R) = 4*obs six1 - 2*obs six0 - 2*obs six2 ∧
    (planarH six2 : Pol ι R) = 4*obs six2 - 4*obs six1 := by
  have h (w : Word) : (planarH w : Pol ι R) = bonds false true w - bonds true false w := rfl
  constructor
  · rw [h]
    change bonds false true [false,false,true,true,true,true] - bonds true false [false,false,true,true,true,true] = _
    simp [bonds,cuts,nextBond,collision0,collision1,collision2,collision3]
    ring
  constructor
  · rw [h]
    change bonds false true [false,true,false,true,true,true] - bonds true false [false,true,false,true,true,true] = _
    simp [bonds,cuts,nextBond,collision0,collision1,collision2,collision3]
    ring
  · rw [h]
    change bonds false true [false,true,true,false,true,true] - bonds true false [false,true,true,false,true,true] = _
    simp [bonds,cuts,nextBond,collision0,collision1,collision2,collision3]
    ring

/-- Evaluated planar eigenrelation on an explicit linear combination. C(e) is a
constant polynomial, not an extra field-dependent coefficient. -/
theorem six_eigen (e : R) (he : e^2-10*e+20=0) :
    let E : Pol ι R := MvPolynomial.C e
    (4-E)*planarH six0 + (2*E-6)*planarH six1 + (2-E)*planarH six2 =
      E*((4-E)*obs six0 +(2*E-6)*obs six1 +(2-E)*obs six2) := by
  dsimp only
  have h : (MvPolynomial.C e : Pol ι R)^2-10*MvPolynomial.C e+20 = 0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat] using congrArg (MvPolynomial.C (σ:=Coord ι)) he
  obtain ⟨a,b,c⟩ := six_action (ι:=ι) (R:=R)
  rw [a,b,c]
  linear_combination (obs six0 - 2*obs six1 + obs six2) * h

theorem two_irrational_energies :
    (5 + (Real.sqrt 5 : ℝ))^2-10*(5+Real.sqrt 5)+20=0 ∧
    (5 - (Real.sqrt 5 : ℝ))^2-10*(5-Real.sqrt 5)+20=0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  constructor <;> nlinarith

/-- Contact at neighboring positions: with center-of-mass momentum zero
and the two plane-wave coefficients (1,b), the contact equation forces
the exchange coefficient b=z⁻¹ except for the zero-momentum root z=1. -/
theorem bethe_contact {z b : ℂ} (hz : z≠0) (h1 : z≠1) :
    (1+z*z⁻¹-2*z⁻¹)+(1+z*z⁻¹-2*z)*b=0 ↔ b=z⁻¹ := by
  constructor
  · intro h
    have eq : (1-z)*(b-z⁻¹)=0 := by
      field_simp [hz] at h ⊢
      linear_combination h/2
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h1.symm))
  · rintro rfl
    field_simp [hz]
    ring

/-- Closing the length-L chain after the contact phase gives z^(L-1)=1. -/
theorem bethe_periodic (J : ℕ) (z : ℂ) (hz : z≠0) :
    z^(J+2)*z⁻¹=1 ↔ z^(J+1)=1 := by
  rw [show J+2=(J+1)+1 by omega, pow_succ, mul_assoc, mul_inv_cancel₀ hz,mul_one]

/-- Complete finite-length consistency: the two reciprocal momenta satisfying
the collision and length-six periodicity have exactly the gauge trace
characteristic polynomial, not a fit to decimal numerical eigenvalues. -/
theorem bethe_six_characteristic (z : ℂ) (hp : z^5=1) (h1 : z≠1) :
    let e := 4-2*(z+z⁻¹)
    e^2-10*e+20=0 := by
  have hz : z≠0 := by intro h; simp [h] at hp
  have h : z^4+z^3+z^2+z+1=0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^4+z^3+z^2+z+1)=0 by linear_combination hp)).resolve_left
    exact sub_ne_zero.mpr h1
  dsimp only
  field_simp [hz]
  linear_combination 4*h

theorem bethe_trace_eigenstate (z : ℂ) (hp : z^5=1) (h1 : z≠1) :
    let E : Pol ι ℂ := MvPolynomial.C (4-2*(z+z⁻¹))
    (4-E)*planarH six0 + (2*E-6)*planarH six1 + (2-E)*planarH six2 =
      E*((4-E)*obs six0 +(2*E-6)*obs six1 +(2-E)*obs six2) :=
  six_eigen _ (bethe_six_characteristic z hp h1)

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.six_action
#print axioms AdS5CFT4.Perturbative.bethe_trace_eigenstate
