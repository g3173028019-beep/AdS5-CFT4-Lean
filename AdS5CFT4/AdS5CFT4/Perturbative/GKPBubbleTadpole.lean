import AdS5CFT4.Perturbative.CuspSunsetMomentum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Common circular Euclidean cutoff for the three genuine
two-dimensional tadpoles in the heavy GKP self-energy.
Only the finite mass-ratio combination is compared with the
source dimensional subtraction. No individual divergent
uncut tadpole is assigned a finite value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKPBubble
open Real Set MeasureTheory Filter
open AdS5CFT4.Perturbative.CuspSunset
open scoped Topology Interval

def tadpoleCut(m R:ℝ):ℝ:=
  1/(2*π)^2*(∫q:ℂ,indicator {q:ℂ | ‖q‖^2≤R} (fun q=>1/(‖q‖^2+m)) q)

theorem tadpole_exact {m R:ℝ}(M:0< m)(P:0 ≤ R):
    tadpoleCut m R=(log (R+m)-log m)/(4*π):=by
  let f:ℝ→ℝ:=indicator (Iic R) (fun s=>1/(s+m))
  have E(q:ℂ):indicator {q:ℂ | ‖q‖^2≤R} (fun q=>1/(‖q‖^2+m)) q=f (‖q‖^2):=by
    unfold f
    by_cases H:‖q‖^2≤R
    · rw [indicator_of_mem (show q∈{q:ℂ | ‖q‖^2≤ R} from H),indicator_of_mem (show ‖q‖^2∈Iic R from H)]
    · rw [indicator_of_notMem (show q∉{q:ℂ | ‖q‖^2≤ R} from H),indicator_of_notMem (show ‖q‖^2∉Iic R from H)]
  unfold tadpoleCut
  simp_rw [E]
  rw [squared_radial f]
  have S:Ioi (0:ℝ)∩Iic R=Ioc 0 R:=by ext s;rfl
  unfold f
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  rw [inter_comm,S,←intervalIntegral.integral_of_le P]
  have Q(s:ℝ)(H:s∈uIcc (0:ℝ) R):0< s+m:=by
    rw [uIcc_of_le P] at H
    linarith [H.1]
  have C:ContinuousOn (fun s=>1/(s+m)) (uIcc (0:ℝ) R):=by
    intro s H
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=exact (Q s H).ne')
  have D(s:ℝ)(H:s∈uIcc (0:ℝ) R):
      HasDerivAt (fun s=>log (s+m)) (1/(s+m)) s:=by
    simpa [one_div] using ((hasDerivAt_id' s).add_const m).log (Q s H).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable,zero_add]
  field_simp [pi_ne_zero] <;>ring

theorem tadpole_ratio {a b:ℝ}(A:0< a)(B:0< b):
    Tendsto (fun R=>tadpoleCut a R-tadpoleCut b R) atTop (𝓝 (log (b/a)/(4*π))):=by
  have H:Tendsto (fun R:ℝ=>(R+a)/(R+b)) atTop (𝓝 1):=by
    have J:Tendsto (fun R:ℝ=>R+b) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
    have K:=((tendsto_inv_atTop_zero.comp J).const_mul (a-b)).const_add 1
    have V:1+(a-b)*(0:ℝ)=1:=by ring
    rw [V] at K
    apply K.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R P
    change 1+(a-b)*(R+b)⁻¹=(R+a)/(R+b)
    field_simp [show R+b≠0 by positivity] <;>ring
  have L:=((continuousAt_log (by norm_num: (1:ℝ)≠0)).tendsto.comp H)
  rw [log_one] at L
  have F:log b-log a=log (b/a):=(log_div B.ne' A.ne').symm
  have K:= (L.const_add (log b-log a)).div_const (4*π)
  simp only [add_zero,zero_add,F] at K
  apply K.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R P
  change (log (b/a)+log ((R+a)/(R+b)))/(4*π)=_
  rw [←F,log_div (by positivity: R+a≠0) (by positivity:R+b≠0),tadpole_exact A P,tadpole_exact B P]
  ring

theorem common_finite_tadpoles:
    Tendsto (fun R:ℝ=>2*tadpoleCut 1 R-tadpoleCut 2 R-tadpoleCut 4 R)
      atTop (𝓝 (3*log 2/(4*π))):=by
  have A:=tadpole_ratio (a:=1) (b:=2) (by norm_num) (by norm_num)
  have B:=tadpole_ratio (a:=1) (b:=4) (by norm_num) (by norm_num)
  have H:=A.add B
  norm_num only [div_one] at H
  have E:log (4:ℝ)=log 2+log 2:=by rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  rw [E] at H
  have V:(log (2:ℝ)/(4*π)+(log 2+log 2)/(4*π))=3*log 2/(4*π):=by ring
  rw [V] at H
  apply H.congr'
  exact Eventually.of_forall fun R=>by simp only [Pi.add_apply];ring

#print axioms tadpole_exact
#print axioms common_finite_tadpoles
end AdS5CFT4.Perturbative.GKPBubble
