import AdS5CFT4.Localization.OrdinaryLineWeakCircle
/-! Actual logarithmic Taylor insertion of the conformal
scalar two-point function on the unit circle, BGT Eq.(3.12-15).
The logarithm is the first variation of the scaling dimension.
A finite chord cutoff is retained through the true position
integral; its divergent endpoint term is removed explicitly.
The resulting finite coefficient agrees with the conventional
conformal gamma continuation, without integrating the uncut
dimension-one distribution. -/
noncomputable section
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryWeak

def logChord(y:ℝ):ℝ:=log (2*sin y)
def logDensity(y:ℝ):ℝ:=cscSq y*logChord y
def logPrim(y:ℝ):ℝ:= -ct y*logChord y-ct y-y

theorem logChord_deriv{y:ℝ}(H:sin y≠0):HasDerivAt logChord (ct y) y:=by
  have D:=((hasDerivAt_sin y).const_mul 2).log (mul_ne_zero (by norm_num) H)
  unfold logChord ct
  convert D using 1
  field_simp [H]
  <;>ring

theorem csc_cot(y:ℝ)(H:sin y≠0):cscSq y-ct y^2=1:=by
  unfold cscSq ct
  rw [div_pow]
  field_simp [H]
  nlinarith [sin_sq_add_cos_sq y]

theorem log_prim_deriv{y:ℝ}(H:sin y≠0):HasDerivAt logPrim (logDensity y) y:=by
  have D:=(((ct_deriv H).neg.mul (logChord_deriv H)).sub (ct_deriv H)).sub (hasDerivAt_id' y)
  convert D using 1
  · rfl
  · unfold logDensity
    simp only [Pi.neg_apply]
    linear_combination -(csc_cot y H)

theorem log_integrable{a:ℝ}(A:0<a)(B:a<π/2):
    IntervalIntegrable logDensity volume a (π-a):=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith)]
  have H(y:ℝ)(hy:y∈Icc a (π-a)):2*sin y≠0:=mul_ne_zero (by norm_num) (sin_nonzero (lt_of_lt_of_le A hy.1) (by linarith [hy.2]))
  unfold logDensity logChord
  exact (csc_cont A B).mul ((continuous_const.mul continuous_sin).continuousOn.log H)

theorem actual_log_period{a:ℝ}(A:0<a)(B:a<π/2):
    (∫y in a..π-a,logDensity y)=2*ct a*(logChord a+1)-π+2*a:=by
  have H:∀y∈uIcc a (π-a),HasDerivAt logPrim (logDensity y) y:=by
    intro y Y
    rw [uIcc_of_le (by linarith)] at Y
    exact log_prim_deriv (sin_nonzero (lt_of_lt_of_le A Y.1) (by linarith [Y.2]))
  rw [integral_eq_sub_of_hasDerivAt H (log_integrable A B)]
  unfold logPrim logChord
  rw [ct_reflect,sin_pi_sub]
  ring

def logResponse(a:ℝ):ℝ:= -2*π*(∫y in a..π-a,logDensity y)
def logCounterterm(a:ℝ):ℝ:= -4*π*ct a*(logChord a+1)

theorem exact_log_subtracted{a:ℝ}(A:0<a)(B:a<π/2):
    logResponse a-logCounterterm a=2*π^2-4*π*a:=by
  unfold logResponse logCounterterm
  rw [actual_log_period A B]
  ring

theorem finite_log_response:
    Tendsto (fun a=>logResponse a-logCounterterm a) (𝓝[>]0) (𝓝 (2*π^2)):=by
  have H:ContinuousAt (fun a:ℝ=>2*π^2-4*π*a) 0:=by fun_prop
  have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:Tendsto (fun a:ℝ=>2*π^2-4*π*a) (𝓝[>]0) (𝓝 (2*π^2)):=by simpa using T
  apply E.congr'
  have A0:∀ᶠ a in 𝓝 (0:ℝ),a∈Iio (π/2):=Iio_mem_nhds (show (0:ℝ)<π/2 by linarith [pi_pos])
  have A:∀ᶠ a in 𝓝[>] (0:ℝ),a∈Iio (π/2):=A0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,A] with a a0 a1
  exact (exact_log_subtracted a0 a1).symm

#print axioms actual_log_period
#print axioms finite_log_response
end AdS5CFT4.Localization.OrdinaryWeak
