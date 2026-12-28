import AdS5CFT4.Gauge.ThermalInstantonLimits
/-! Independent string-frame static F1 probes of the regular
exterior D(-1) shell. This is a special class of cutoff trial
worldsheets, not a classification of all minimal/quantum Wilson
loop saddles. In particular a positive spatial horizon area
density is not automatically the global spatial minimum. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set Matrix MeasureTheory AdS5CFT4.Moduli.Black
open scoped Topology
def strRed(gs Q L H a r:ℝ):ℝ:=sqrt (field gs Q L H a r)
def temporalGram(gs Q L H a r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    Matrix.diagonal ![strRed gs Q L H a r*lapse L H r,strRed gs Q L H a r*(r/L)^2]
def spatialGram(gs Q L H a r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    Matrix.diagonal ![strRed gs Q L H a r*(r/L)^2,strRed gs Q L H a r*(r/L)^2]
def verticalGram(gs Q L H a r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    Matrix.diagonal ![strRed gs Q L H a r*lapse L H r,strRed gs Q L H a r/lapse L H r]
theorem actual_vertical_density {gs Q L H a r:ℝ}(hg:0<gs)(hq:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:H<r):
    sqrt (det (verticalGram gs Q L H a r))=strRed gs Q L H a r:=by
  have F:0<lapse L H r:=AdS5CFT4.Localization.BlackStringWeyl.lapse_pos hL hH.le hr
  rw [verticalGram,det_diagonal]
  norm_num [Fin.prod_univ_two]
  rw [show strRed gs Q L H a r*lapse L H r*(strRed gs Q L H a r/lapse L H r)=strRed gs Q L H a r^2 by
    field_simp [F.ne'],sqrt_sq (sqrt_nonneg _)]
theorem temporal_density_zero {gs Q L H a:ℝ}(hg:0<gs)(hq:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a):
    Tendsto (fun r:ℝ=>sqrt (det (temporalGram gs Q L H a r))) (𝓝[>] H) (𝓝 0):=by
  have F:Continuous (strRed gs Q L H a):=(actual_continuous hL hH ha).sqrt
  have C:ContinuousAt (lapse L H) H:=by
    have N:ContinuousAt (fun r:ℝ=>H^4/r^2) H:=continuousAt_const.div
      (show ContinuousAt (fun r:ℝ=>r^2) H by fun_prop) (show (fun r:ℝ=>r^2) H≠0 from pow_ne_zero 2 hH.ne')
    unfold lapse
    exact (((continuous_id.pow 2).continuousAt.sub N).div_const (L^2))
  have E:lapse L H H=0:=by unfold lapse;field_simp [hH.ne'];ring
  have B:=((F.continuousAt.mul C).mul (F.continuousAt.mul (show ContinuousAt (fun r:ℝ=>(r/L)^2) H by fun_prop))).sqrt
  have T:=B.tendsto.mono_left (show 𝓝[>] H≤𝓝 H from nhdsWithin_le_nhds)
  simp only [E,mul_zero,zero_mul,sqrt_zero] at T
  apply T.congr'
  filter_upwards with r
  rw [temporalGram,det_diagonal]
  norm_num [Fin.prod_univ_two]
theorem actual_spatial_density {gs Q L H a r:ℝ}(hg:0<gs)(hq:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:H≤r):
    sqrt (det (spatialGram gs Q L H a r))=strRed gs Q L H a r*(r/L)^2 ∧
    sqrt gs*(H/L)^2≤sqrt (det (spatialGram gs Q L H a r)):=by
  have P:0<strRed gs Q L H a r:=sqrt_pos.mpr (actual_positive hg hq hL hH ha r)
  have C:gs≤field gs Q L H a r:=by
    unfold field;have G:=Green_positive hL hH (lt_of_lt_of_le ha (le_max_right r a));linarith [mul_nonneg hq G.le]
  have E:sqrt (det (spatialGram gs Q L H a r))=strRed gs Q L H a r*(r/L)^2:=by
    rw [spatialGram,det_diagonal]
    norm_num [Fin.prod_univ_two,←sq]
    rw [sqrt_sq (by positivity)]
  refine ⟨E,?_⟩
  rw [E]
  unfold strRed
  exact mul_le_mul (sqrt_le_sqrt C) (pow_le_pow_left₀ (div_nonneg hH.le hL.le) (div_le_div_of_nonneg_right hr hL.le) 2)
    (sq_nonneg _) (sqrt_nonneg _)
def trialEnergy(gs Q L H a R ell r:ℝ):ℝ:=2*(∫u in r..R,strRed gs Q L H a u)+
    ell*sqrt (det (temporalGram gs Q L H a r))
theorem trial_screening_limit {gs Q L H a R ell:ℝ}(hg:0<gs)(hq:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hR:H<R):
    Tendsto (trialEnergy gs Q L H a R ell) (𝓝[>] H)
      (𝓝 (2*(∫u in H..R,strRed gs Q L H a u))):=by
  have C:Continuous (strRed gs Q L H a):=(actual_continuous hL hH ha).sqrt
  have D:Continuous (fun r:ℝ=>∫u in r..R,strRed gs Q L H a u):=by
    have H:Continuous (fun r:ℝ=>∫u in R..r,strRed gs Q L H a u):=C.continuous_primitive R
    simpa only [intervalIntegral.integral_symm R] using H.neg
  have A:=((D.continuousAt (x:=H)).tendsto.mono_left nhdsWithin_le_nhds).const_mul 2
  have B:=(temporal_density_zero hg hq hL hH ha).const_mul ell
  simpa [trialEnergy] using A.add B
#print axioms actual_vertical_density
#print axioms actual_spatial_density
#print axioms trial_screening_limit
end AdS5CFT4.Gauge.ThermalInstanton
