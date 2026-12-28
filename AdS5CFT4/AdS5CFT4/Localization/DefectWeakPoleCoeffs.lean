import AdS5CFT4.Localization.DefectWeakLowOPE
/-! Actual variable-dimension long-block Gauss coefficients at Δ∈[1,2].
The uniform polynomial coefficient bound gives convergence of the
regularized residue as Δ decreases to the unitarity endpoint. -/
noncomputable section
open Real Complex
open scoped ENNReal
namespace AdS5CFT4.Localization.DefectWeak
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.DefectLine.SignAudit

def gp(d:ℝ):ScalarSeries:=gauss (d+1:ℝ) (d+2:ℝ) (2*d+4:ℝ)
def step(d:ℝ)(n:ℕ):ℝ:=((d+1+n)*(d+2+n))/((n+1:ℝ)*(2*d+4+n))
def rCoeff(d:ℝ):ℕ→ℝ
  | 0 => 1
  | n+1 => step d n*rCoeff d n
theorem regular(d:ℝ)(H:1≤d):Regular (2*d+4:ℝ):=by
  intro n
  have K:0<2*d+4+n:=by positivity
  rw [←Complex.ofReal_natCast,←Complex.ofReal_add]
  exact_mod_cast K.ne'
theorem gp_radius(d:ℝ)(H:1≤d):1≤(gp d).radius:=gauss_radius _ _ _ (regular d H)
theorem coeff_exact(d:ℝ)(H:1≤d)(n:ℕ):(gp d).coeff n=(rCoeff d n:ℂ):=by
  induction n with
  |zero=>
    rw [←sum_at_zero (gp d) (by simpa only [eNorm_zero] using zero_lt_one.trans_le (gp_radius d H)),gp,gauss_normalization];rfl
  |succ n IH=>
    have E:=gauss_step ((d+1:ℝ):ℂ) ((d+2:ℝ):ℂ) ((2*d+4:ℝ):ℂ) (regular d H) n
    change ((n:ℂ)+1)*((2*d+4:ℝ)+(n:ℂ))*(gp d).coeff (n+1)=
      ((d+1:ℝ)+(n:ℂ))*((d+2:ℝ)+(n:ℂ))*(gp d).coeff n at E
    rw [IH] at E
    have D:0<(n+1:ℝ)*(2*d+4+n):=by positivity
    have K:((n:ℂ)+1)*((2*d+4:ℝ)+(n:ℂ))≠0:=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_add,←Complex.ofReal_mul]
      exact_mod_cast D.ne'
    apply mul_left_cancel₀ K
    rw [E]
    have R:(n+1:ℝ)*(2*d+4+n)*rCoeff d (n+1)=(d+1+n)*(d+2+n)*rCoeff d n:=by
      rw [rCoeff,step]
      have A:(n+1:ℝ)≠0:=by positivity
      have B:2*d+4+n≠0:=by positivity
      field_simp [A,B]
    exact_mod_cast R.symm

theorem step_pos{d:ℝ}(H:1≤d)(n:ℕ):0<step d n:=by unfold step;positivity
theorem step_bound{d:ℝ}(H:1≤d)(K:d≤2)(n:ℕ):step d n≤(n+3:ℝ)/(n+1):=by
  unfold step
  have A:0<(n+1:ℝ):=by positivity
  have B:0<2*d+4+n:=by positivity
  apply (div_le_div_iff₀ (mul_pos A B) A).mpr
  have E:(d+1+n)*(d+2+n)≤(n+3)*(n+4):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have F:(n+3:ℝ)*(n+4)≤(n+3)*(2*d+4+n):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (E.trans F) A.le]
theorem coeff_pos{d:ℝ}(H:1≤d)(n:ℕ):0<rCoeff d n:=by
  induction n with
  |zero=>norm_num [rCoeff]
  |succ n IH=>rw [rCoeff];exact mul_pos (step_pos H n) IH
theorem coeff_bound{d:ℝ}(H:1≤d)(K:d≤2)(n:ℕ):rCoeff d n≤(n+1:ℝ)*((n:ℝ)+2)/2:=by
  induction n with
  |zero=>norm_num [rCoeff]
  |succ n IH=>
    rw [rCoeff]
    calc
      _≤((n+3:ℝ)/(n+1))*((n+1:ℝ)*((n:ℝ)+2)/2):=
        mul_le_mul (step_bound H K n) IH (coeff_pos H n).le (by positivity)
      _= _:=by push_cast;field_simp;ring

theorem coeff_cont(n:ℕ):ContinuousAt (fun d:ℝ↦rCoeff d n) 1:=by
  induction n with
  |zero=>simp [rCoeff,continuousAt_const]
  |succ n IH=>
    change ContinuousAt (fun d:ℝ↦step d n*rCoeff d n) 1
    apply ContinuousAt.mul _ IH
    unfold step
    have A:Continuous (fun d:ℝ↦(d+1+n)*(d+2+n)):=by fun_prop
    have B:Continuous (fun d:ℝ↦((n+1:ℝ)*(2*d+4+n))) :=by fun_prop
    apply A.continuousAt.div B.continuousAt
    have D:0<(n+1:ℝ)*(2*1+4+n):=by positivity
    exact D.ne'

#print axioms coeff_exact
#print axioms coeff_bound
#print axioms coeff_cont
end AdS5CFT4.Localization.DefectWeak
