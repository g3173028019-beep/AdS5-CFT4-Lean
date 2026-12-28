import AdS5CFT4.SUSY.TwistSolitonProbe
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Actual fixed-internal-angle F1 worldsheet wrapping the spatial
cigar, using the pulled-back metric from §3.3. The dimensionless
integrand is regular at u=1 and the boundary subtraction removes
exactly the leading divergent term. Prove a rigorous strictly
negative renormalized action bound, not merely numerical proximity
to the source's stated value. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace AdS5CFT4.SUSY.SpatialSoliton
def ratio(u:ℝ):ℝ:=(u^2-1)/(u^4+u^2+1)
def excess(u:ℝ):ℝ:=√(1+ratio u)-1
theorem ratio_original{u:ℝ}(h:1<u): (u^2-1)^2/(u^6-1)=ratio u:=by
 have H:0<u^6-1:=sub_pos.mpr (one_lt_pow₀ h (by decide))
 unfold ratio
 field_simp [H.ne',show u^4+u^2+1≠0 by positivity] <;>ring
/-- The metric determinant on r,φ at fixed internal angles. -/
theorem detF1{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r):
 φMetric L Q r 0/K L (r0 L Q) r=
 1+ratio (r/(r0 L Q)):=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 have U:1<r/(r0 L Q):=(lt_div_iff₀ H0).mpr (by simpa using hr)
 rw [←ratio_original U]
 unfold φMetric K f A r0
 have F:1-(Q*L^2)^6/r^6≠0:=(f_pos H0 hr).ne'
 have E:(r/(Q*L^2))^6-1≠0:=by positivity [show 1<(r/(Q*L^2))^6 from one_lt_pow₀ U (by decide)]
 have HD:r^6-L^12*Q^6≠0:=by
  apply sub_ne_zero.mpr
  have H: (r0 L Q)^6<r^6:=pow_lt_pow_left₀ hr H0.le (by decide)
  have HE:(r0 L Q)^6=L^12*Q^6:=by unfold r0;ring
  rw [HE] at H
  exact H.ne'
 field_simp [hL.ne',hQ.ne',HR.ne',F,E] <;>ring_nf
lemma ratio_bounds{u:ℝ}(h:1≤u):0≤ratio u ∧ ratio u≤1/u^2:=by
 have hu:0<u:=by linarith
 have E:0<u^4+u^2+1:=by positivity
 unfold ratio
 constructor
 · exact div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith:0≤u+1)]) E.le
 · apply (div_le_div_iff₀ E (pow_pos hu _)).2
   nlinarith only [sq_nonneg u]
lemma excess_bounds{u:ℝ}(h:1≤u):0≤excess u ∧ excess u≤1/(2*u^2):=by
 have Q:=ratio_bounds h
 have D:0≤1+ratio u:=by linarith [Q.1]
 have E:=Real.sq_sqrt D
 have S:1≤√(1+ratio u):=by nlinarith [Real.sqrt_nonneg (1+ratio u)]
 have T:√(1+ratio u)≤1+ratio u/2:=by
  nlinarith [sq_nonneg (ratio u),Real.sqrt_nonneg (1+ratio u)]
 unfold excess
 constructor
 · linarith
 · rw [show (1/(2*u^2):ℝ)=(1/u^2)/2 by ring]
   linarith [Q.2]
lemma excess_cont:Continuous excess:=by
 unfold excess ratio
 have H:Continuous (fun u:ℝ=> (u^2-1)/(u^4+u^2+1)):=by
  exact ((continuous_id.pow 2).sub continuous_const).div
    (((continuous_id.pow 4).add (continuous_id.pow 2)).add continuous_const) (fun u=>by change u^4+u^2+1≠0;positivity)
 exact ((continuous_const.add H).sqrt).sub continuous_const
def upperBound(u:ℝ):ℝ:=1/(2*u^2)
lemma upper_eq{u:ℝ}(hu:0<u):upperBound u=(1/2:ℝ)*u^(-2:ℝ):=by
 unfold upperBound
 rw [Real.rpow_neg hu.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
 ring
lemma upper_int:IntegrableOn upperBound (Ioi (1:ℝ)):=by
 have H:=integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) (show (0:ℝ)<1 by norm_num)
 apply (H.const_mul (1/2:ℝ)).congr
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
 exact (upper_eq (by linarith [mem_Ioi.mp hu])).symm
theorem integrable_excess:IntegrableOn excess (Ioi (1:ℝ)):=by
 apply upper_int.mono' excess_cont.aestronglyMeasurable
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
 have Q:=excess_bounds hu.le
 rw [Real.norm_eq_abs,abs_of_nonneg Q.1]
 exact Q.2
lemma upper_integral:∫u in Ioi (1:ℝ),upperBound u=1/2:=by
 have H:=integral_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) (show (0:ℝ)<1 by norm_num)
 have E:∫u in Ioi (1:ℝ),upperBound u=(1/2)*∫u in Ioi (1:ℝ),u^(-2:ℝ):=by
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact upper_eq (by linarith [mem_Ioi.mp hu])
 rw [E,H];norm_num
theorem excess_integral_bounds:
 0≤∫u in Ioi (1:ℝ),excess u ∧ (∫u in Ioi (1:ℝ),excess u)≤1/2:=by
 constructor
 · exact integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu;exact (excess_bounds hu.le).1)
 · rw [←upper_integral]
   apply integral_mono_ae integrable_excess upper_int
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
   exact (excess_bounds hu.le).2
def regAction(lam:ℝ):ℝ:=√lam/3*((∫u in Ioi (1:ℝ),excess u)-1)
theorem negative_action{lam:ℝ}(h:0<lam):
 -√lam/3≤regAction lam ∧ regAction lam≤ -√lam/6 ∧ 0<exp (-regAction lam):=by
 have B:=excess_integral_bounds
 have H:0<√lam:=Real.sqrt_pos.mpr h
 unfold regAction
 constructor
 · nlinarith [mul_nonneg H.le B.1]
 constructor
 · nlinarith [mul_nonneg H.le (sub_nonneg.mpr B.2)]
 · exact exp_pos _
/-- D1 domain wall tension from physical induced warp and the
D3 flux/adS string radius relation lam=4πgs N and L²/α'=√lam. -/
theorem domain_wall_tension{Q L α gs lam:ℝ}(hL:0<L)(hα:0<α)(hg:0<gs)(hlam:0<lam)
 (N:ℕ)(flux:lam=4*π*gs*(N:ℝ))(radius:L^2/α=√lam):
 (r0 L Q)^2/L^2/(2*π*α*gs)=2*(N:ℝ)*Q^2/√lam:=by
 unfold r0
 have E:0<√lam:=Real.sqrt_pos.mpr hlam
 have F:L^2=α*√lam:=(div_eq_iff hα.ne').mp radius |>.trans (mul_comm _ _)
 rw [show (Q*L^2)^2/L^2/(2*π*α*gs)=Q^2*L^2/(2*π*α*gs) by field_simp [hL.ne'] <;>ring,F]
 field_simp [Real.pi_ne_zero,hg.ne',hα.ne',E.ne']
 have J:(√lam)^2=4*π*gs*(N:ℝ):=(Real.sq_sqrt hlam.le).trans flux
 linear_combination Q^2*J
#print axioms detF1
#print axioms integrable_excess
#print axioms excess_integral_bounds
#print axioms negative_action
#print axioms domain_wall_tension
end AdS5CFT4.SUSY.SpatialSoliton
