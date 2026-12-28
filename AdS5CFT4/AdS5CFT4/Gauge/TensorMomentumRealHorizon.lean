import AdS5CFT4.Gauge.TensorMomentumRealFlux
import AdS5CFT4.Gauge.TensorMomentumHorizon
/-! Actual finite-real-frequency physical horizon tensor canonical
chart and its exact positive absorptive Wronskian. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology ComplexConjugate
def rkHorPair (k ω:ℝ) (h:0<ω) (t:ℝ):UP:=
  fromOptical (narrowRealK k ω h) (rkWave k ω h) (rkMomentum k ω h) t
def rkHorChart (k ω:ℝ) (h:0<ω) (s:ℝ):UP:=
  rkHorPair k ω h ((s-(narrowRealK k ω h).a)/width (narrowRealK k ω h))
theorem rkCanonical_row (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (p:t∈Ioo (0:ℝ) 1):
    let B:=narrowRealK k ω h
    let F:=rkHorPair k ω h
    HasDerivAt F ((width B:ℝ)•canonicalRow (-I*(ω:ℂ)) k (rad B t) (F t)) t:=by
  have eq:(-I*(ω:ℂ))^2= -(ω:ℂ)^2:=by
    calc (-I*(ω:ℂ))^2=I^2*(ω:ℂ)^2:=by ring
      _=_:=by rw [I_sq];ring
  apply transform_optical_tensor k _ _ _ p (rkWave_d k h p)
  rw [eq]
  apply (rkMomentum_d k h p).congr_deriv;ring
theorem rkHorChart_d (k:ℝ) {ω:ℝ} (h:0<ω) {s:ℝ} (p:s∈Ioo (narrowRealK k ω h).a 1):
    HasDerivAt (rkHorChart k ω h) (canonicalRow (-I*(ω:ℂ)) k s (rkHorChart k ω h s)) s:=by
  let B:=narrowRealK k ω h
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr p.1) w,(div_lt_one w).mpr (by unfold width;linarith [p.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by
    simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (rkHorChart k ω h) _ s:=(rkCanonical_row k h T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  unfold rkHorChart
  change (1/width B:ℝ)•((width B:ℝ)•canonicalRow (-I*(ω:ℂ)) k (rad B ((s-B.a)/width B)) (rkHorPair k ω h ((s-B.a)/width B)))=_
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨p.1.le,p.2⟩),smul_smul,one_div_mul_cancel w.ne',one_smul]
theorem rkHorPair_cont (k ω:ℝ) (h:0<ω):
    ContinuousOn (rkHorPair k ω h) (Ico (0:ℝ) 1):=by
  let B:=narrowRealK k ω h
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (rkEnv k ω h) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (RealFrequency.phase ω B) (Ico (0:ℝ) 1):=fun _ ht=>(band_phase_cont ht.2 ω B).continuousWithinAt
  have Z:ContinuousOn (rkPrime k ω h) (Ico (0:ℝ) 1):=(rkPrime_cont k ω h).mono Ico_subset_Icc_self
  have U:ContinuousOn (rkWave k ω h) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (rkMomentum k ω h) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (I*(ω:ℂ))).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem rkHorChart_cont (k ω:ℝ) (h:0<ω):
    ContinuousOn (rkHorChart k ω h) (Ico (narrowRealK k ω h).a 1):=by
  have D:Continuous (fun x:ℝ=>(x-(narrowRealK k ω h).a)/width (narrowRealK k ω h)):=(continuous_id.sub continuous_const).div_const _
  exact (rkHorPair_cont k ω h).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem rkCanonical_flux (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    (workC (rkHorPair k ω h t)).im=ω:=by
  have e:=rkFlux_constant k h ht
  let B:=narrowRealK k ω h
  have a:(scale B t*invScale B t:ℝ)=1:=by unfold invScale;field_simp [(scale_pos B t).ne']
  unfold workC rkHorPair fromOptical
  change (conj (↑(scale B t)*rkWave k ω h t)*(↑(invScale B t)*rkMomentum k ω h t+↑(mix B t)*rkWave k ω h t)).im=_
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  unfold rkFlux at e
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im] at e
  linear_combination (norm:=ring) e+
      ((rkWave k ω h t).re*(rkMomentum k ω h t).im-(rkWave k ω h t).im*(rkMomentum k ω h t).re)*a
#print axioms rkHorChart_d
#print axioms rkCanonical_flux
end AdS5CFT4.Gauge.TensorMomentum
