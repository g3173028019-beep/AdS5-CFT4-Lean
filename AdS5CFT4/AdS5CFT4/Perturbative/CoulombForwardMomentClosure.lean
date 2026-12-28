import AdS5CFT4.Perturbative.CoulombForwardSpectralMoments

/-! Independent polynomial velocity recurrence closes every
spectral moment and matches the previously measured true Feynman
simplex coefficient. No dispersion relation was imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Real MeasureTheory Set
open scoped Interval

theorem moment_zero:velocityPrimitive 0 1=1/3:=by
  unfold velocityPrimitive velocityDensity
  norm_num [integral_pow]

theorem ant_jet(n:ℕ)(y:ℝ):
    HasDerivAt (fun t:ℝ=>t^3*(1-t^2)^(n+1))
      ((2*(n:ℝ)+5)*velocityDensity (n+1) y-2*((n:ℝ)+1)*velocityDensity n y) y:=by
  have A:HasDerivAt (fun t:ℝ=>1-t^2) (-2*y) y:=by
    convert (hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).pow 2) using 1 <;> first | rfl | simp [id_eq] | ring
  convert ((hasDerivAt_id y).pow 3).mul (A.pow (n+1)) using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq,pow_one,mul_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    unfold velocityDensity
    simp only [Nat.add_comm 1 n,pow_succ (1-y^2) n]
    ring

theorem velocity_recurrence(n:ℕ):
    (2*(n:ℝ)+5)*velocityPrimitive (n+1) 1=2*((n:ℝ)+1)*velocityPrimitive n 1:=by
  have B:Continuous (fun y:ℝ=>(2*(n:ℝ)+5)*velocityDensity (n+1) y-2*((n:ℝ)+1)*velocityDensity n y):=
    ((velocity_cont (n+1)).const_mul _).sub ((velocity_cont n).const_mul _)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun y _=>ant_jet n y) (B.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((velocity_cont (n+1)).const_mul _ |>.intervalIntegrable _ _)
      ((velocity_cont n).const_mul _ |>.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at H
  simp only [one_pow,one_mul,sub_self,zero_pow (by omega: n+1≠0),zero_pow (by decide: (3:ℕ)≠0),mul_zero,zero_mul,sub_zero] at H
  change (2*(n:ℝ)+5)*velocityPrimitive (n+1) 1-2*((n:ℝ)+1)*velocityPrimitive n 1=0 at H
  linarith

def momentClosed(n:ℕ):ℝ:=2*4^n*((n:ℝ)+1)*(n.factorial:ℝ)^2/(2*n+3).factorial

theorem closed_recurrence(n:ℕ):
    (2*(n:ℝ)+5)*momentClosed (n+1)=2*((n:ℝ)+1)*momentClosed n:=by
  unfold momentClosed
  have T:(2*n+3+1+1).factorial=(2*n+3+1+1)*(2*n+3+1)*(2*n+3).factorial:=by
    rw [Nat.factorial_succ (2*n+3+1),Nat.factorial_succ (2*n+3)]
    ring
  rw [show 2*(n+1)+3=2*n+3+1+1 by omega,T,Nat.factorial_succ n]
  push_cast
  rw [pow_succ (4:ℝ) n]
  have F:((2*n+3).factorial:ℝ)≠0:=by positivity
  have A:(2*(n:ℝ)+3+1)≠0:=by positivity
  have B:(2*(n:ℝ)+3+1+1)≠0:=by positivity
  field_simp [F,A,B] <;>ring

theorem velocity_moments_closed(n:ℕ):velocityPrimitive n 1=momentClosed n:=by
  induction n with
  | zero=>rw [moment_zero];norm_num [momentClosed,Nat.factorial]
  | succ n IH=>
    have A:=velocity_recurrence n
    rw [IH] at A
    have B:=closed_recurrence n
    have N:2*(n:ℝ)+5≠0:=by positivity
    apply mul_left_cancel₀ N
    exact A.trans B.symm

/-- Same coefficient obtained independently from the actual weighted
Feynman simplex moment n,0 (CoulombMassive.cube_moment and
exact_series_coefficient, previously kernel-checked). -/
def forwardBoxCoefficient(M:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)*(n.factorial:ℝ)^2/(M^(n+2)*(2*n+3).factorial)

theorem full_spectral_matches_coefficient {M:ℝ}(P:0<M)(n:ℕ):
    ∫s in Ioi (4*M),spectralDensity M n s=forwardBoxCoefficient M n:=by
  rw [actual_spectral_moment P n,velocity_moments_closed]
  unfold spectralScale momentClosed forwardBoxCoefficient
  rw [mul_pow,pow_succ (4:ℝ) n,pow_succ M (n+1)]
  have F:((2*n+3).factorial:ℝ)≠0:=by positivity
  have A:(4:ℝ)^n≠0:=by positivity
  have B:M^(n+1)≠0:=pow_ne_zero _ P.ne'
  field_simp [F,A,B,P.ne'] <;>ring

#print axioms velocity_moments_closed
#print axioms full_spectral_matches_coefficient
end AdS5CFT4.Perturbative.CoulombForward
