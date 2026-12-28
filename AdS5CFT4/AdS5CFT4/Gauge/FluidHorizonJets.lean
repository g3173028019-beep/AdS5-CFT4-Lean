import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Arbitrary local first-gradient conformal fluid jet, in a local
Lorentz rest frame. The genuine normalized timelike velocity along
each boundary coordinate line and positive temperature profile give
the derivatives, rather than inserting a guessed expansion tensor.
Constitutive ideal stress is the classical AdS5 equation-of-state input. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real
open scoped BigOperators
abbrev Ax:=Fin 4
abbrev Sp:=Fin 3
def eta(i:Ax):ℝ:=if i=0 then -1 else 1
def flat(i j:Ax):ℝ:=if i=j then eta i else 0
def gradientNorm(M:Ax→Sp→ℝ)(μ:Ax):ℝ:=∑i:Sp,(M μ i)^2
def vel(M:Ax→Sp→ℝ)(μ:Ax)(t:ℝ):Ax→ℝ:=Fin.cases (sqrt (1+t^2*gradientNorm M μ)) (fun i=>t*M μ i)
def rest:Ax→ℝ:=![1,0,0,0]
def bgrad(M:Ax→Sp→ℝ)(μ i:Ax):ℝ:=![0,M μ 0,M μ 1,M μ 2] i
def Hline(H:ℝ)(B:Ax→ℝ)(μ:Ax)(t:ℝ):ℝ:=H*exp (B μ*t)
def expansion(M:Ax→Sp→ℝ):ℝ:=∑i:Sp,M i.succ i
def acc(M:Ax→Sp→ℝ)(i:Sp):ℝ:=M 0 i
def fluidStress(H A:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(μ:Ax)(t:ℝ)(i j:Ax):ℝ:=
    A*Hline H B μ t^4*(4*(vel M μ t i*vel M μ t j)+flat i j)
theorem actual_norm(M:Ax→Sp→ℝ)(μ:Ax)(t:ℝ):
    ∑i:Ax,eta i*(vel M μ t i)^2= -1:=by
  have G:0≤gradientNorm M μ:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have P:0≤1+t^2*gradientNorm M μ:=by positivity
  rw [Fin.sum_univ_succ]
  norm_num [vel,eta,sq_sqrt P]
  simp_rw [show ∀i:Sp, (t*M μ i)^2=t^2*(M μ i)^2 by intro i;ring,←Finset.mul_sum]
  unfold gradientNorm
  ring
theorem rest_actual(M:Ax→Sp→ℝ)(μ i:Ax):vel M μ 0 i=rest i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · norm_num [vel,rest]
  · rw [show vel M μ 0 j.succ=0 from by simp [vel]]
    fin_cases j <;>rfl
theorem actual_velocity_jet(M:Ax→Sp→ℝ)(μ i:Ax):
    HasDerivAt (fun t=>vel M μ t i) (bgrad M μ i) 0:=by
  fin_cases i
  · have C:HasDerivAt (fun t:ℝ=>1+t^2*gradientNorm M μ) 0 0:=by
      convert ((hasDerivAt_pow 2 (0:ℝ)).mul_const (gradientNorm M μ)).const_add 1 using 1
      norm_num
    convert C.sqrt (by norm_num) using 1 <;>norm_num [vel,bgrad]
  · change HasDerivAt (fun t:ℝ=>t*M μ 0) (M μ 0) 0
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (M μ 0)
  · change HasDerivAt (fun t:ℝ=>t*M μ 1) (M μ 1) 0
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (M μ 1)
  · change HasDerivAt (fun t:ℝ=>t*M μ 2) (M μ 2) 0
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (M μ 2)
theorem actual_temp_jet(H:ℝ)(B:Ax→ℝ)(μ:Ax):
    Hline H B μ 0=H ∧ HasDerivAt (Hline H B μ) (H*B μ) 0:=by
  unfold Hline
  constructor
  · simp
  · simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (B μ)).exp).const_mul H
theorem stress_jet(H A:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(μ i j:Ax):
    HasDerivAt (fun t=>fluidStress H A B M μ t i j)
      (A*H^4*(4*B μ*(4*rest i*rest j+flat i j)+4*(bgrad M μ i*rest j+rest i*bgrad M μ j))) 0:=by
  have H0: Hline H B μ 0=H:=(actual_temp_jet H B μ).1
  have T:=((actual_temp_jet H B μ).2.fun_pow 4).const_mul A
  have U:=(((actual_velocity_jet M μ i).fun_mul (actual_velocity_jet M μ j)).const_mul 4).add_const (flat i j)
  unfold fluidStress
  apply (T.fun_mul U).congr_deriv
  simp only [H0,rest_actual]
  ring
def stressDiv(H A:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(j:Ax):ℝ:=
    ∑μ:Ax,deriv (fun t=>fluidStress H A B M μ t μ j) 0
theorem actual_energy_conservation (H A:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ):
    stressDiv H A B M 0=4*A*H^4*(3*B 0+expansion M):=by
  unfold stressDiv expansion
  simp_rw [(stress_jet H A B M _ _ _).deriv]
  norm_num [Fin.sum_univ_succ,rest,bgrad,flat,eta]
  ring
theorem actual_momentum_conservation(H A:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(j:Sp):
    stressDiv H A B M j.succ=4*A*H^4*(B j.succ+acc M j):=by
  unfold stressDiv acc
  simp_rw [(stress_jet H A B M _ _ _).deriv]
  fin_cases j <;>norm_num [Fin.sum_univ_succ,rest,bgrad,flat,eta] <;>ring
theorem ideal_constraints {H A:ℝ}(hp:0<H)(ap:0<A)(B:Ax→ℝ)(M:Ax→Sp→ℝ):
    (∀j:Ax,stressDiv H A B M j=0) ↔ B 0= -expansion M/3 ∧ ∀j:Sp,B j.succ= -acc M j:=by
  have C:4*A*H^4≠0:=by positivity
  constructor
  · intro E
    have U:=E 0
    rw [actual_energy_conservation] at U
    have V:3*B 0+expansion M=0:=(mul_eq_zero.mp U).resolve_left C
    refine ⟨by linarith,?_⟩
    intro j
    have U:=E j.succ
    rw [actual_momentum_conservation] at U
    have V:B j.succ+acc M j=0:=(mul_eq_zero.mp U).resolve_left C
    linarith
  · rintro ⟨U,V⟩ j
    refine Fin.cases ?_ ?_ j
    · rw [actual_energy_conservation,U];ring
    · intro i
      rw [actual_momentum_conservation,V];ring
#print axioms actual_norm
#print axioms ideal_constraints
end AdS5CFT4.Gauge.FluidHorizon
