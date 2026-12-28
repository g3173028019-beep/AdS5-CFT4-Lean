import AdS5CFT4.Localization.EqualDefectLogData
/-! Actual selected strong-coupling logarithmic limits at every s≥2.
The coefficient of log r, after subtracting the literal log-free
source terms, is extracted from the true angular measurement.
The nonzero result forces nonprotected bosonic weighted OPE data;
it does not split degenerate operators or long superprimaries. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect.Equal

def kt2(r:ℝ):ℝ:=-2/(1-r^2)^3
def kt1(r:ℝ):ℝ:=-2/(1-r^2)-4*r^2/(1-r^2)^3
def kt0(r:ℝ):ℝ:=-2/(1-r^2)-12/5*r^2/(1-r^2)^3

theorem exact_scaled_log {s:ℕ}(S:1<s){r:ℝ}(R:0<r)(H:r<1):
    spinProject s (fun x=>chan2 r x-reg2 r x)/(r^(s+4)*log r)=kt2 r*radialAngular s r/angularMass s ∧
    spinProject s (fun x=>chan1 r x-reg1 r x)/(r^(s+2)*log r)=kt1 r*radialAngular s r/angularMass s ∧
    spinProject s (fun x=>chan0 r x-reg0 r x)/(r^(s+2)*log r)=kt0 r*radialAngular s r/angularMass s:=by
  have E:log r≠0:=(Real.log_neg R H).ne
  have F:1-r^2≠0:=by nlinarith [mul_pos (sub_pos.mpr H) (show 0<1+r by linarith)]
  have M:angularMass s≠0:=(angularMass_pos s).ne'
  obtain ⟨A,B,C⟩:=actual_log_difference R H s
  obtain ⟨D,J,K⟩:=log_projection S R H
  rw [A,B,C,D,J,K,Real.log_pow]
  norm_num
  unfold kt2 kt1 kt0 coef1 coef2
  simp only [pow_add]
  constructor
  · field_simp [pow_ne_zero s R.ne',R.ne',E,F,M] <;> ring
  · constructor <;>field_simp [pow_ne_zero s R.ne',R.ne',E,F,M] <;>ring

lemma kt2_limit:Tendsto kt2 (𝓝[>] (0:ℝ)) (𝓝 (-2)):=by
  have C:ContinuousAt kt2 0:=by
    unfold kt2
    fun_prop (disch := norm_num)
  simpa [kt2] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
lemma kt1_limit:Tendsto kt1 (𝓝[>] (0:ℝ)) (𝓝 (-2)):=by
  have C:ContinuousAt kt1 0:=by
    unfold kt1
    fun_prop (disch := norm_num)
  simpa [kt1] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
lemma kt0_limit:Tendsto kt0 (𝓝[>] (0:ℝ)) (𝓝 (-2)):=by
  have C:ContinuousAt kt0 0:=by
    unfold kt0
    fun_prop (disch := norm_num)
  simpa [kt0] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem measured_log_limits {s:ℕ}(S:1<s):
    Tendsto (fun r:ℝ =>spinProject s (fun x=>chan2 r x-reg2 r x)/(r^(s+4)*log r))
      (𝓝[>] (0:ℝ)) (𝓝 (-2)) ∧
    Tendsto (fun r:ℝ =>spinProject s (fun x=>chan1 r x-reg1 r x)/(r^(s+2)*log r))
      (𝓝[>] (0:ℝ)) (𝓝 (-2)) ∧
    Tendsto (fun r:ℝ =>spinProject s (fun x=>chan0 r x-reg0 r x)/(r^(s+2)*log r))
      (𝓝[>] (0:ℝ)) (𝓝 (-2)):=by
  have Q:=(radial_angular_limit s)
  have T2:=(kt2_limit.mul Q).div_const (angularMass s)
  have T1:=(kt1_limit.mul Q).div_const (angularMass s)
  have T0:=(kt0_limit.mul Q).div_const (angularMass s)
  have E:(-2*angularMass s)/angularMass s=(-2:ℝ):=by field_simp [(angularMass_pos s).ne']
  rw [E] at T2 T1 T0
  constructor
  · apply T2.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
    exact (exact_scaled_log S R.1 R.2).1.symm
  · constructor
    · apply T1.congr'
      filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
      exact (exact_scaled_log S R.1 R.2).2.1.symm
    · apply T0.congr'
      filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
      exact (exact_scaled_log S R.1 R.2).2.2.symm

#print axioms exact_scaled_log
#print axioms measured_log_limits
end AdS5CFT4.Localization.UnequalDefect.Equal
