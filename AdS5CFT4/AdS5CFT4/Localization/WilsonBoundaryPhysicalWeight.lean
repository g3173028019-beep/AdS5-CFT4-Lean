import AdS5CFT4.Localization.WilsonBoundaryStrongDominant
/-! Physical-region strong boundary phase (1203.1913 Eq.22–23).
The normalized circle logarithm has a genuine global chord
Lipschitz bound and converges uniformly to 4π|Re z|.
This makes moving exterior roots approaching the circle safe. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv w z_ne z_cont)
open CurvatureNotebookBessel (z_conj w_conj w_inversion)
open SchurGas (circle)

lemma sinhc_measured(u:ℝ):BoundaryFlavor.sinhc u=(1/2)*∫t in (-1:ℝ)..1,Real.exp (u*t):=by
  by_cases U:u=0
  · subst u
    simp [BoundaryFlavor.sinhc_zero,intervalIntegral.integral_const,smul_eq_mul]
    <;>norm_num
  · have H(t:ℝ):HasDerivAt (fun t:ℝ=>Real.exp (u*t)/u) (Real.exp (u*t)) t:=by
      have J:=((hasDerivAt_id' t).const_mul u).exp.div_const u
      convert J using 1
      field_simp [U]
      <;>ring
    have C:Continuous (fun t:ℝ=>Real.exp (u*t)):=Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t) (C.intervalIntegrable _ _),BoundaryFlavor.sinhc,if_neg U,Real.sinh_eq]
    rw [mul_neg, mul_one]
    ring

lemma sinhc_relative(u v:ℝ):BoundaryFlavor.sinhc u≤Real.exp (|u-v|) * BoundaryFlavor.sinhc v:=by
  have CC(a:ℝ):Continuous (fun t:ℝ=>Real.exp (a*t)):=Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have H: (∫t in (-1:ℝ)..1,Real.exp (u*t))≤∫t in (-1:ℝ)..1,Real.exp (|u-v|) * Real.exp (v*t):=by
    apply intervalIntegral.integral_mono_on (by norm_num) ((CC u).intervalIntegrable _ _) ((continuous_const.mul (CC v)).intervalIntegrable _ _)
    intro t T
    change Real.exp (u*t)≤Real.exp (|u-v|)*Real.exp (v*t)
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have V:|t|≤1:=abs_le.2 T
    have J:(u-v)*t≤|u-v|:=calc
      _≤|(u-v)*t|:=le_abs_self _
      _=|u-v| * |t|:=abs_mul _ _
      _≤|u-v| * 1:=mul_le_mul_of_nonneg_left V (abs_nonneg _)
      _=_:=mul_one _
    linarith
  rw [intervalIntegral.integral_const_mul] at H
  rw [sinhc_measured u,sinhc_measured v]
  have T:=mul_le_mul_of_nonneg_left H (show 0≤(1/2:ℝ) by norm_num)
  nlinarith

lemma log_sinhc_lipschitz(u v:ℝ):
    |Real.log (BoundaryFlavor.sinhc u)-Real.log (BoundaryFlavor.sinhc v)|≤|u-v|:=by
  have H(a b:ℝ):Real.log (BoundaryFlavor.sinhc a)≤|a-b|+Real.log (BoundaryFlavor.sinhc b):=by
    have J:=Real.log_le_log (BoundaryFlavor.sinhc_pos a) (sinhc_relative a b)
    rw [Real.log_mul (Real.exp_ne_zero _) (BoundaryFlavor.sinhc_pos b).ne',Real.log_exp] at J
    exact J
  have J:=H v u
  rw [abs_sub_comm v u] at J
  exact abs_le.2 ⟨by linarith,by linarith [H u v]⟩

lemma w_re_z(t:ℝ):(w t).re=2*(z t).re:=by
  have H:zinv t=conj (z t):=by rw [←z_inversion,z_conj]
  unfold w
  change (z t+zinv t).re=_
  rw [H,Complex.add_re,Complex.conj_re]
  ring

def physWeight(g t:ℝ):ℝ:=logReal g t/g
def physLimit(t:ℝ):ℝ:=4*π*|(z t).re|

lemma physWeight_lip{g:ℝ}(G:0<g)(s t:ℝ):
    |physWeight g s-physWeight g t|≤4*π*‖z s-z t‖:=by
  have H:=log_sinhc_lipschitz (4*π*g*(z s).re) (4*π*g*(z t).re)
  have L:logReal g s=Real.log (BoundaryFlavor.sinhc (4*π*g*(z s).re)):=by
    unfold logReal
    rw [w_re_z]
    congr 2
    ring
  have R:logReal g t=Real.log (BoundaryFlavor.sinhc (4*π*g*(z t).re)):=by
    unfold logReal
    rw [w_re_z]
    congr 2
    ring
  unfold physWeight
  rw [←sub_div,abs_div,abs_of_pos G,div_le_iff₀ G,L,R]
  apply H.trans
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity :0≤4*π*g)]
  have J:|(z s).re-(z t).re|≤‖z s-z t‖:=by rw [←Complex.sub_re];exact Complex.abs_re_le_norm _
  calc _≤4*π*g*‖z s-z t‖:=mul_le_mul_of_nonneg_left J (by positivity)
       _=_:=by ring

lemma physLimit_lip(s t:ℝ):
    |physLimit s-physLimit t|≤4*π*‖z s-z t‖:=by
  unfold physLimit
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity :0≤4*π)]
  exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [←Complex.sub_re];exact Complex.abs_re_le_norm _)) (by positivity)

lemma physWeight_error{g:ℝ}(G:0<g)(t:ℝ):
    |physWeight g t-physLimit t|≤2*Real.sqrt (8*π*g)/g:=by
  have R:0≤4*π*g*|(z t).re|:=by positivity
  have H:logReal g t=4*π*g*|(z t).re|+remLog (8*π*g*|(z t).re|):=by
    unfold logReal
    rw [w_re_z]
    have E:2*π*g*(2*(z t).re)=4*π*g*(z t).re:=by ring
    rw [E,←BoundaryFlavor.sinhc_abs,abs_mul,abs_of_pos (by positivity :0<4*π*g),log_sinhc_split R]
    ring_nf
  have J:|(z t).re|≤1:=(Complex.abs_re_le_norm _).trans (by rw [z_norm])
  unfold physWeight physLimit
  rw [H,show (4*π*g*|(z t).re|+remLog (8*π*g*|(z t).re|))/g-4*π*|(z t).re|=remLog (8*π*g*|(z t).re|)/g by field_simp [G.ne'];ring,
    abs_div,abs_of_pos G]
  apply div_le_div_of_nonneg_right _ G.le
  have V:0≤8*π*g*|(z t).re|:=by positivity
  exact ((remLog_abs V).trans (log_sqrt_bound V)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left J (show 0≤8*π*g by positivity)])) (by norm_num))

lemma physWeight_point(t:ℝ):Tendsto (fun g=>physWeight g t) atTop (𝓝 (physLimit t)):=by
  have H:=Real.continuous_sqrt.continuousAt.tendsto.comp (show Tendsto (fun g:ℝ=>g⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero)
  have T:=H.const_mul (2*Real.sqrt (8*π))
  simp only [Real.sqrt_zero,mul_zero] at T
  have J:Tendsto (fun g:ℝ=>2*Real.sqrt (8*π*g)/g) atTop (𝓝 0):=by
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    change 2*Real.sqrt (8*π)*Real.sqrt (g⁻¹)=_
    rw [Real.sqrt_inv,Real.sqrt_mul (by positivity : 0≤8*π)]
    field_simp [G.ne',(Real.sqrt_pos.2 G).ne']
    nlinarith [Real.sq_sqrt G.le]
  apply Metric.tendsto_atTop.2
  intro ε E
  rcases Metric.tendsto_atTop.1 J ε E with ⟨G,HG⟩
  refine ⟨max G 1,?_⟩
  intro g D
  have G':0<g:=zero_lt_one.trans_le ((le_max_right _ _).trans D)
  rw [Real.dist_eq]
  have K:=HG g ((le_max_left _ _).trans D)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at K
  exact (physWeight_error G' t).trans_lt K

#print axioms log_sinhc_lipschitz
#print axioms physWeight_lip
#print axioms physWeight_point
end AdS5CFT4.Localization.BoundaryDressing
