import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
/-! # Independent fixed-integer Bessel angular ratio at strong coupling
For the standard angular representative I_J(x)=π⁻¹∫₀^π
exp(x cos t) cos(J t) dt of modified Bessel at integer J, prove
I_J/I₀→1 by true concentration of the normalized exponential
measure on [0,π], then I_J/I₁→1. This avoids rebuilding the
large historical chiral oscillator closure or assuming the
asymptotic Debye expansion. No uniformity in growing J is claimed.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeBesselAngular

def weight(x t:ℝ):ℝ:=exp (x*cos t)
def I(n:ℕ)(x:ℝ):ℝ:=∫t in (0:ℝ)..π,weight x t*cos ((n:ℝ)*t)

theorem weight_cont(x:ℝ):Continuous (weight x):=continuous_exp.comp (continuous_const.mul continuous_cos)
theorem int_cont(n:ℕ)(x:ℝ):Continuous (fun t ↦weight x t*cos ((n:ℝ)*t)):=
  (weight_cont x).mul (continuous_cos.comp (continuous_const.mul continuous_id))

theorem base(x:ℝ):I 0 x=∫t in (0:ℝ)..π,weight x t:=by simp [I]
theorem lower {x d:ℝ}(X:0≤x)(D:0<d)(DP:d≤π):
    d*exp (x*cos d)≤I 0 x:=by
  have W:=weight_cont x
  have H: (∫t in (0:ℝ)..d,exp (x*cos d))≤∫t in (0:ℝ)..d,weight x t:=by
    apply intervalIntegral.integral_mono_on D.le intervalIntegrable_const (W.intervalIntegrable _ _)
    intro t T
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi T.1 DP T.2) X
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  have H1:0≤∫t in d..π,weight x t:=
    intervalIntegral.integral_nonneg DP (fun t _ ↦(exp_pos _).le)
  have H2:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (W.intervalIntegrable (0:ℝ) d) (W.intervalIntegrable d π)
  rw [base]
  linarith only [H,H1,H2]

theorem base_pos {x:ℝ}(X:0≤x):0<I 0 x:=by
  have P:0<π/2:=by positivity
  exact (mul_pos P (exp_pos _)).trans_le (lower X P (by linarith [pi_pos]))

theorem local_bound(n:ℕ){ε:ℝ}(E:0<ε):
    ∃d:ℝ,0<d ∧ d<π ∧ ∀t∈Icc (0:ℝ) d,|cos ((n:ℝ)*t)-1|≤ε:=by
  have H:ContinuousAt (fun t:ℝ ↦cos ((n:ℝ)*t)) 0:=
    (continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
  rw [ContinuousAt,show cos ((n:ℝ)*0)=1 by simp] at H
  obtain ⟨r,R,P⟩:=Metric.tendsto_nhds_nhds.mp H ε E
  let d:=min (r/2) (π/2)
  have D:0<d:=lt_min (by positivity) (by positivity)
  have D1:d<π:=(min_le_right _ _).trans_lt (by linarith [pi_pos])
  refine ⟨d,D,D1,?_⟩
  intro t T
  have L:dist t 0<r:=by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg T.1]
    exact T.2.trans_lt ((min_le_left _ _).trans_lt (by linarith : r/2<r))
  have W:|cos ((n:ℝ)*t)-1|<ε:=by simpa only [Real.dist_eq] using P L
  exact W.le

theorem point_bound {n:ℕ}{x d ε:ℝ}(X:0≤x)(D:0<d)(DP:d<π)(E:0≤ε)
    (L:∀t∈Icc (0:ℝ) d,|cos ((n:ℝ)*t)-1|≤ε){t:ℝ}(T:t∈Icc (0:ℝ) π):
    |weight x t*(cos ((n:ℝ)*t)-1)|≤ε*weight x t+2*exp (x*cos d):=by
  have W:0<weight x t:=exp_pos _
  rw [abs_mul,abs_of_pos W]
  by_cases A:t≤d
  · have H:=mul_le_mul_of_nonneg_left (L t ⟨T.1,A⟩) (exp_pos (x*cos t)).le
    unfold weight at *
    nlinarith only [H,exp_pos (x*cos d)]
  · have H:|cos ((n:ℝ)*t)-1|≤2:=by
      rw [abs_le]
      exact ⟨by linarith [neg_one_le_cos ((n:ℝ)*t)],by linarith [cos_le_one ((n:ℝ)*t)]⟩
    have K:weight x t≤exp (x*cos d):=exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi D.le T.2 (le_of_not_ge A)) X)
    have M:=mul_le_mul K H (abs_nonneg _) (exp_pos _).le
    linarith only [M,mul_nonneg E W.le]

theorem integrated_bound {n:ℕ}{x d ε:ℝ}(X:0≤x)(D:0<d)(DP:d<π)(E:0≤ε)
    (L:∀t∈Icc (0:ℝ) d,|cos ((n:ℝ)*t)-1|≤ε):
    |I n x-I 0 x|≤ε*I 0 x+2*π*exp (x*cos d):=by
  have W:=weight_cont x
  have F:=int_cont n x
  have U:Continuous (fun t:ℝ ↦weight x t*(cos ((n:ℝ)*t)-1)):=
    W.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const)
  have A:I n x-I 0 x=∫t in (0:ℝ)..π,weight x t*(cos ((n:ℝ)*t)-1):=by
    rw [I,base,←intervalIntegral.integral_sub (F.intervalIntegrable _ _) (W.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have H:|∫t in (0:ℝ)..π,weight x t*(cos ((n:ℝ)*t)-1)|≤
      ∫t in (0:ℝ)..π,|weight x t*(cos ((n:ℝ)*t)-1)|:=by
    rw [←Real.norm_eq_abs,intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le]
    exact norm_integral_le_integral_norm _
  have K: (∫t in (0:ℝ)..π,|weight x t*(cos ((n:ℝ)*t)-1)|)≤
      ∫t in (0:ℝ)..π,ε*weight x t+2*exp (x*cos d):=by
    apply intervalIntegral.integral_mono_on pi_pos.le (U.abs.intervalIntegrable _ _)
      (((W.const_mul ε).add continuous_const).intervalIntegrable _ _)
    exact fun t T ↦point_bound X D DP E L T
  rw [intervalIntegral.integral_add ((W.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,←base,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at K
  rw [A]
  linarith only [H,K]

theorem tail_ratio {x d:ℝ}(X:0≤x)(D:0<d)(DP:d<π):
    2*π*exp (x*cos d)/I 0 x≤(4*π/d)*exp (-x*(cos (d/2)-cos d)):=by
  have P:0<d/2:=by positivity
  have M:=lower X P (by linarith)
  have Q:0<I 0 x:=base_pos X
  have Z:0<(d/2)*exp (x*cos (d/2)):=mul_pos P (exp_pos _)
  calc
    _≤2*π*exp (x*cos d)/((d/2)*exp (x*cos (d/2))):=
      div_le_div_of_nonneg_left (by positivity) Z M
    _=_:=by
      rw [show -x*(cos (d/2)-cos d)=x*cos d-x*cos (d/2) by ring,exp_sub]
      field_simp [D.ne',(exp_pos (x*cos (d/2))).ne'] <;>ring

theorem angle_ratio_base(n:ℕ):Tendsto (fun x:ℝ ↦I n x/I 0 x) atTop (𝓝 1):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  obtain ⟨d,D,DP,L⟩:=local_bound n (show 0<ε/2 by positivity)
  have G:0<cos (d/2)-cos d:=sub_pos.mpr
    (cos_lt_cos_of_nonneg_of_le_pi (by positivity) DP.le (by linarith))
  have T:Tendsto (fun x:ℝ ↦(4*π/d)*exp (-x*(cos (d/2)-cos d))) atTop (𝓝 0):=by
    have A:Tendsto (fun x:ℝ ↦x*(cos (d/2)-cos d)) atTop atTop:=tendsto_id.atTop_mul_const G
    have B:Tendsto (fun x:ℝ ↦ -x*(cos (d/2)-cos d)) atTop atBot:=by simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp A
    simpa only [Function.comp_def,mul_zero] using (tendsto_exp_atBot.comp B).const_mul (4*π/d)
  have F:=T.eventually (gt_mem_nhds (show 0<ε/2 by positivity))
  filter_upwards [eventually_ge_atTop (0:ℝ),F] with x X B
  have P:0<I 0 x:=base_pos X
  have K:=integrated_bound X D DP (by positivity : 0≤ε/2) L
  have R:=tail_ratio X D DP
  rw [Real.dist_eq,show I n x/I 0 x-1=(I n x-I 0 x)/I 0 x by field_simp [P.ne'],
    abs_div,abs_of_pos P]
  calc
    _≤ε/2+2*π*exp (x*cos d)/I 0 x:=by
      apply (div_le_iff₀ P).2
      rw [add_mul,div_mul_cancel₀ _ P.ne']
      exact K
    _<ε:=by linarith only [R,B]

theorem fixed_ratio(n:ℕ):Tendsto (fun x:ℝ ↦I n x/I 1 x) atTop (𝓝 1):=by
  have H:∀ᶠx:ℝ in atTop,0<I 1 x/I 0 x:=(angle_ratio_base 1).eventually (lt_mem_nhds zero_lt_one)
  have T: Tendsto (fun x:ℝ ↦(I n x/I 0 x)/(I 1 x/I 0 x)) atTop (𝓝 (1/1)):=
    (angle_ratio_base n).div (angle_ratio_base 1) one_ne_zero
  simp only [div_one] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ),H] with x X Q
  have P:0<I 0 x:=base_pos X
  have Y:0<I 1 x:=by simpa only [zero_mul] using (lt_div_iff₀ P).1 Q
  field_simp [P.ne',Y.ne']

#print axioms integrated_bound
#print axioms fixed_ratio
end AdS5CFT4.Localization.LatitudeBesselAngular
