import AdS5CFT4.Perturbative.CoulombMassiveDomain

/-! # Exact first derivative coefficients of the one-loop W-box

Integrate each literal parameter monomial with the independently
measured mixed moments. Fixed positive mass and actual momentum
invariants; no Taylor/integral interchange is assumed here.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Set MeasureTheory Finset
open scoped BigOperators

def monom (p q : ℕ) (z : Cube) := weight z*(U z)^p*(V z)^q

theorem monom_L1 (p q : ℕ) : Integrable (monom p q) cubeMeasure := by
  apply Integrable.of_integral_ne_zero
  unfold monom
  rw [cube_moment]
  positivity

def pp : Fin 6→ℕ×ℕ := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def cc (M s t : ℝ) : Fin 6→ℝ :=
  ![1/M^2,2*s/M^3,2*t/M^3,3*s^2/M^4,6*s*t/M^4,3*t^2/M^4]

def approxDensity (M s t : ℝ) (z : Cube) :=
  ∑ i : Fin 6, cc M s t i*monom (pp i).1 (pp i).2 z

def approx (M s t : ℝ) :=
  1/(6*M^2)+(s+t)/(60*M^3)+(2*s^2+s*t+2*t^2)/(840*M^4)

theorem approx_eq {M : ℝ} (hM : 0<M) (s t : ℝ) (z : Cube) :
    approxDensity M s t z=weight z/M^2*(1+2*(delta s t z/M)+3*(delta s t z/M)^2) := by
  simp [approxDensity,cc,pp,monom,delta,Fin.sum_univ_succ]
  field_simp <;>ring

theorem approx_L1 (M s t : ℝ) : Integrable (approxDensity M s t) cubeMeasure := by
  unfold approxDensity
  exact integrable_finsetSum _ (fun i _=>(monom_L1 (pp i).1 (pp i).2).const_mul (cc M s t i))

theorem approx_integral (M s t : ℝ) : (∫z,approxDensity M s t z ∂cubeMeasure)=approx M s t := by
  unfold approxDensity
  rw [integral_finsetSum _ (fun i _=>(monom_L1 (pp i).1 (pp i).2).const_mul (cc M s t i))]
  simp_rw [integral_const_mul,monom,cube_moment]
  norm_num [cc,pp,approx,Fin.sum_univ_succ]
  ring

#print axioms approx_eq
#print axioms approx_integral
end AdS5CFT4.Perturbative.CoulombMassive
