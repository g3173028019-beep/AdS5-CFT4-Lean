import AdS5CFT4.Gauge.TensorZeroModeContinuity
/-! The actual zero-frequency horizon envelope obeys the original
optical rows and extends regularly to the horizon. The genuine
closed-family seam converges to its physical canonical pair. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
def zeroEnv (k:ℝ) (B:Band) (t:ℝ):ℂ:=extn (zeroAwareMode k B 0) t
def zeroPrime (k:ℝ) (B:Band) (t:ℝ):ℂ:= -tail (amp B (weightMap k B*zeroAwareMode k B 0)) t
theorem originTime_d (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):HasDerivAt (originTime B) (speed B t) t:=by
  have r:=rad_interior B h.2
  have D:HasDerivAt (fun y=>T (rad B y)-T (rad B 0)) (speed B t) t:=by
    apply (((dT ⟨by linarith [r.1],r.2⟩).comp t (rad_deriv B h)).sub_const _).congr_deriv
    unfold speed;ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y p
  unfold originTime;rw [if_pos p.2]
theorem zeroTail_d (B:Band) (U:S) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    HasDerivAt (zeroTail B U) (-(speed B t:ℂ)*tail (amp B U) t) t:=by
  have C:ContinuousAt (timeAmp B U) t:=(Complex.continuous_ofReal.continuousAt.comp (originTime_cont B h.2)).mul (amp_cont B U).continuousAt
  have M:Measurable (timeAmp B U):=(Complex.continuous_ofReal.measurable.comp (originTime_meas B)).mul (amp_cont B U).measurable
  have A:HasDerivAt (tail (timeAmp B U)) (-timeAmp B U t) t:=
    intervalIntegral.integral_hasDerivAt_left (timeAmp_interval B U (Ioo_subset_Icc_self h)) M.stronglyMeasurable.stronglyMeasurableAtFilter C
  have J:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  apply (A.sub (((originTime_d B h).ofReal_comp).mul J)).congr_deriv
  unfold timeAmp;ring
theorem zeroEnv_d (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖<1) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    HasDerivAt (zeroEnv k B) ((speed B t:ℂ)*zeroPrime k B t) t:=by
  have D:=((zeroTail_d B (weightMap k B*zeroAwareMode k B 0) h).const_add 1)
  have E:HasDerivAt (fun x=>1+zeroTail B (weightMap k B*zeroAwareMode k B 0) x) ((speed B t:ℂ)*zeroPrime k B t) t:=by
    apply D.congr_deriv;unfold zeroPrime;ring
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
  exact zero_mode_law k B p (Ioo_subset_Icc_self ht)
theorem zeroPrime_d (k:ℝ) (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    HasDerivAt (zeroPrime k B) ((speed B t:ℂ)*(tensorV k (rad B t):ℂ)*zeroEnv k B t) t:=by
  let U:=zeroAwareMode k B 0
  have J:=tail_d (t:=t) (amp_cont B (weightMap k B*U)).measurable (amp_bound B (weightMap k B*U)) (amp_cont B _).continuousAt
  apply J.neg.congr_deriv
  rw [neg_neg,weighted_amp k B U (Ioo_subset_Icc_self h),tensor_density_exact k B h]
  unfold zeroEnv U;push_cast;ring
def zeroHorPair (k:ℝ) (B:Band) (t:ℝ):UP:=fromOptical B (zeroEnv k B) (zeroPrime k B) t
theorem zeroPair_d (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖<1) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    HasDerivAt (zeroHorPair k B) ((width B:ℝ)•canonicalRow 0 k (rad B t) (zeroHorPair k B t)) t:=by
  apply transform_optical_tensor k _ _ _ h (zeroEnv_d k B p h)
  apply (zeroPrime_d k B h).congr_deriv;ring
theorem zeroHorPair_cont (k:ℝ) (B:Band):ContinuousOn (zeroHorPair k B) (Icc (0:ℝ) 1):=by
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I':Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (zeroEnv k B) (Icc (0:ℝ) 1):=(ext_cont _).continuousOn
  have Z:ContinuousOn (zeroPrime k B) (Icc (0:ℝ) 1):=(tail_cont (amp_cont B _).measurable (amp_bound B _)).neg
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul E).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul Z).add (((Complex.continuous_ofReal.comp C).continuousOn).mul E))
theorem zeroHorPair_tip (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖<1):zeroHorPair k B 1=(1,0):=by
  have E:zeroEnv k B 1=1:=by
    have A:=zero_mode_law k B p (show (1:ℝ)∈Icc 0 1 by norm_num)
    unfold zeroEnv;simpa [zeroTail,tail] using A
  have R:rad B 1=1:=by rw [rad_linear_band B (by norm_num)];unfold width;ring
  unfold zeroHorPair fromOptical zeroPrime scale invScale mix
  rw [E,R];simp [tail,black]
def awareEnvSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=extn (zeroAwareMode k B q) 0
def awarePrimeSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:= -extn (closedGrowthOp B q (weightMap k B*zeroAwareMode k B q)) 0
def awareWaveSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=halfDC q B 0*awareEnvSeam k B q
def awareMomentumSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=halfDC q B 0*(-q*awareEnvSeam k B q+awarePrimeSeam k B q)
def awareHorSeam (k:ℝ) (B:Band) (q:ℂ):UP:=
  ((scale B 0:ℂ)*awareWaveSeam k B q,(invScale B 0:ℂ)*awareMomentumSeam k B q+(mix B 0:ℂ)*awareWaveSeam k B q)
theorem awareHor_cont (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖≤1/2):
    ContinuousWithinAt (awareHorSeam k B) edgeSet 0:=by
  have M:=aware_mode_cont k B p
  have W:ContinuousWithinAt (fun q=>weightMap k B*zeroAwareMode k B q) edgeSet 0:=continuousWithinAt_const.mul M
  have E:ContinuousWithinAt (awareEnvSeam k B) edgeSet 0:=edge_ext_eval_cont M
  have P:ContinuousWithinAt (awarePrimeSeam k B) edgeSet 0:=(edge_ext_eval_cont (closedGrowth_apply_cont (by simp) B W)).neg
  have H:ContinuousWithinAt (fun q=>halfDC q B 0) edgeSet 0:=by
    unfold halfDC;exact (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousWithinAt
  have U:ContinuousWithinAt (awareWaveSeam k B) edgeSet 0:=H.mul E
  have V:ContinuousWithinAt (awareMomentumSeam k B) edgeSet 0:=H.mul ((continuousWithinAt_id.neg.mul E).add P)
  exact (continuousWithinAt_const.mul U).prodMk ((continuousWithinAt_const.mul V).add (continuousWithinAt_const.mul U))
theorem awareHor_open (k:ℝ) (B:Band) {q:ℂ} (h:0<q.re):
    awareHorSeam k B q=kSeamHor k B q:=by
  unfold awareHorSeam awareWaveSeam awareMomentumSeam awareEnvSeam awarePrimeSeam kSeamHor kSeamWave kSeamMomentum kSeamEnv kSeamPrime
  rw [aware_mode_open h,closedGrowth_open h]
theorem grow_zero_tail (B:Band) (U:S) {t:ℝ} (ht:t≤1):growTailC 0 B U t=tail (amp B U) t:=by
  unfold growTailC growC
  simp only [mul_zero,zero_mul,Complex.exp_zero,one_mul]
  unfold tail;apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro y hy;unfold dAmpC decayC;rw [if_pos hy.2];simp
theorem awareHor_zero (k:ℝ) (B:Band):awareHorSeam k B 0=zeroHorPair k B 0:=by
  have P:awarePrimeSeam k B 0=zeroPrime k B 0:=by
    unfold awarePrimeSeam closedGrowthOp;rw [dif_pos (by simp)]
    have E:=ext_val (closedGrowthCLM (0:ℂ) (by simp) B (weightMap k B*zeroAwareMode k B 0)) zseg
    change extn (closedGrowthCLM (0:ℂ) (by simp) B (weightMap k B*zeroAwareMode k B 0)) 0=_ at E
    rw [E]
    change -growTailC 0 B (weightMap k B*zeroAwareMode k B 0) 0=_
    rw [grow_zero_tail B _ (by norm_num)];rfl
  unfold awareHorSeam awareWaveSeam awareMomentumSeam awareEnvSeam zeroHorPair fromOptical zeroEnv halfDC
  rw [P];simp
#print axioms zeroPair_d
#print axioms zeroHorPair_tip
#print axioms awareHor_cont
#print axioms awareHor_zero
end AdS5CFT4.Gauge.TensorMomentum.Static
