import AdS5CFT4.Localization.WilsonBoundaryStrongFirst
/-! Exact split of the measured angular log. The near-zero
boundary piece is real, continuous, nonpositive, and bounded
by log(1+v), which permits a genuine moving-domain majorant. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def remRatio(v:ℝ):ℝ:=if v=0 then 1 else (1-Real.exp (-v))/v
def remLog(v:ℝ):ℝ:=Real.log (remRatio v)
def rem(g a:ℝ):ℝ:=2/π*∫t in (0:ℝ)..π/2,narrow (delta g a) (Real.sin t)*remLog (8*π*g*Real.sin t)

lemma remRatio_pos(v:ℝ):0<remRatio v:=by
  by_cases V:v=0
  · simp [remRatio,V]
  · rw [remRatio,if_neg V]
    rcases lt_or_gt_of_ne V with A|A
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith))) A
    · exact div_pos (sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith))) A

lemma remRatio_dslope:remRatio=dslope (fun v:ℝ=>1-Real.exp (-v)) 0:=by
  funext v
  by_cases V:v=0
  · subst v
    have H:HasDerivAt (fun v:ℝ=>1-Real.exp (-v)) 1 0:=by
      have D:HasDerivAt (fun x:ℝ=>Real.exp (-x)) (-1) 0:=by
        simpa only [neg_zero, Real.exp_zero,neg_mul,one_mul] using (hasDerivAt_neg' (0:ℝ)).exp
      simpa using D.const_sub 1
    simp [remRatio,H.deriv]
  · rw [dslope_of_ne _ V,slope]
    simp [remRatio,V,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma remRatio_cont:Continuous remRatio:=by
  rw [remRatio_dslope]
  have C:Continuous (fun x:ℝ=>1-Real.exp (-x)):=by fun_prop
  have D:DifferentiableAt ℝ (fun x:ℝ=>1-Real.exp (-x)) 0:=by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases X:x=0
  · subst x;exact continuousAt_dslope_same.mpr D
  · exact (continuousAt_dslope_of_ne X).mpr C.continuousAt

lemma remLog_cont:Continuous remLog:=remRatio_cont.log (fun v=>(remRatio_pos v).ne')

lemma ratio_bounds {v:ℝ}(V:0≤v):1/(1+v)≤remRatio v ∧ remRatio v≤1:=by
  by_cases Z:v=0
  · simp [remRatio,Z]
  · have P:0<v:=lt_of_le_of_ne V (Ne.symm Z)
    rw [remRatio,if_neg Z]
    constructor
    · have H:1+v≤Real.exp v:=by simpa [add_comm] using Real.add_one_le_exp v
      have E:0<Real.exp v:=Real.exp_pos _
      have B:Real.exp (-v)≤(1+v)⁻¹:=by rw [Real.exp_neg];exact (inv_le_inv₀ E (by positivity)).mpr H
      rw [le_div_iff₀ P]
      have J:1-(1+v)⁻¹=v/(1+v):=by field_simp [(show 1+v≠0 by positivity)] <;> ring
      rw [div_mul_eq_mul_div,one_mul,←J]
      linarith
    · rw [div_le_one P]
      have H:=Real.add_one_le_exp (-v)
      linarith

lemma remLog_bounds{v:ℝ}(V:0≤v): -Real.log (1+v)≤remLog v ∧ remLog v≤0:=by
  have H:=ratio_bounds V
  have A:=Real.log_le_log (by positivity:0<1/(1+v)) H.1
  have B:=Real.log_le_log (remRatio_pos v) H.2
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one,zero_sub] at A
  rw [Real.log_one] at B
  exact ⟨A,B⟩
lemma remLog_abs{v:ℝ}(V:0≤v):|remLog v|≤Real.log (1+v):=by
  have H:=remLog_bounds V
  rw [abs_of_nonpos H.2]
  linarith

lemma log_sinhc_split{v:ℝ}(V:0≤v):
    Real.log (BoundaryFlavor.sinhc v)=v+remLog (2*v):=by
  by_cases Z:v=0
  · simp [Z,BoundaryFlavor.sinhc_zero,remLog,remRatio]
  · have P:0<v:=lt_of_le_of_ne V (Ne.symm Z)
    have E:BoundaryFlavor.sinhc v=Real.exp v*remRatio (2*v):=by
      rw [BoundaryFlavor.sinhc,if_neg Z,remRatio,if_neg (mul_ne_zero (by norm_num) Z),Real.sinh_eq,
        show -(2*v)= -v+ -v by ring,Real.exp_add,Real.exp_neg]
      have H:Real.exp v≠0:=Real.exp_ne_zero _
      field_simp [Z,H] <;> ring
    rw [E,Real.log_mul (Real.exp_ne_zero _) (remRatio_pos _).ne',Real.log_exp]
    rfl

theorem exact_split{g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    Real.log (signedF g a)=first g a+rem g a:=by
  rw [exact_quarter G a A]
  unfold angular first rem
  have D:0<delta g a:=delta_pos G (by exact_mod_cast A)
  have C:Continuous (fun t=>narrow (delta g a) (Real.sin t)):=by
    unfold narrow
    exact continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
      (fun t=>(show 0<delta g a^2+Real.sin t^2 by positivity).ne')
  have E:∀t∈uIcc (0:ℝ) (π/2),narrow (delta g a) (Real.sin t)*Real.log (BoundaryFlavor.sinhc (4*π*g*Real.sin t))=
      narrow (delta g a) (Real.sin t)*(4*π*g*Real.sin t)+narrow (delta g a) (Real.sin t)*remLog (8*π*g*Real.sin t):=by
    intro t T
    rw [uIcc_of_le (by positivity:0≤π/2)] at T
    have S:0≤Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi T.1 (by linarith [T.2,Real.pi_pos])
    rw [log_sinhc_split (by positivity),show 2*(4*π*g*Real.sin t)=8*π*g*Real.sin t by ring]
    ring
  have I:IntervalIntegrable (fun t:ℝ=>narrow (delta g a) (Real.sin t)*(4*π*g*Real.sin t)) volume 0 (π/2):=(C.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  have J:IntervalIntegrable (fun t:ℝ=>narrow (delta g a) (Real.sin t)*remLog (8*π*g*Real.sin t)) volume 0 (π/2):=(C.mul (remLog_cont.comp (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_add I J]
  ring

#print axioms exact_split
#print axioms remLog_abs
end AdS5CFT4.Localization.BoundaryDressing
