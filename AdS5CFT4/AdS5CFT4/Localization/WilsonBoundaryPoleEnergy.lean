import Mathlib
/-! Actual isolated mirror-pole energy (arXiv:1203.1913 (74)--(75)).
The logarithm must not be expanded under the integral at q=0.
The nonnegative improper integral is evaluated exactly; no full
boundary TBA or all-charge large-L error estimate is asserted. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def poleLog(c q:ℝ):ℝ:=Real.log (1+c^2/q^2)
def primitive(c q:ℝ):ℝ:=q*Real.log (q^2+c^2)-2*(q*Real.log q)+2*c*Real.arctan (q/c)

lemma poleLog_nonneg(c q:ℝ):0≤poleLog c q:=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
lemma primitive_zero(c:ℝ):primitive c 0=0:=by simp [primitive]
lemma primitive_cont(c:ℝ)(C:0<c):Continuous (primitive c):=by
  unfold primitive
  have H:Continuous (fun q:ℝ=>Real.log (q^2+c^2)):=
    ((continuous_id.pow 2).add continuous_const).log (fun q=>(show 0<q^2+c^2 by positivity).ne')
  exact ((continuous_id.mul H).sub (continuous_const.mul Real.continuous_mul_log)).add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const c)))

lemma log_split(c q:ℝ)(Q:0<q):poleLog c q=Real.log (q^2+c^2)-2*Real.log q:=by
  unfold poleLog
  rw [show 1+c^2/q^2=(q^2+c^2)/q^2 by field_simp [Q.ne'] <;> ring,Real.log_div (by positivity) (pow_ne_zero _ Q.ne'),Real.log_pow]
  norm_num

lemma primitive_D{c q:ℝ}(C:0<c)(Q:0<q):HasDerivAt (primitive c) (poleLog c q) q:=by
  have N:q^2+c^2≠0:=by positivity
  have D:HasDerivAt (fun x:ℝ=>x^2+c^2) (2*q) q:=by
    simpa using ((hasDerivAt_id q).pow 2).add_const (c^2)
  have E:=D.log N
  have X:HasDerivAt (fun x:ℝ=>x*Real.log (x^2+c^2)) (1*Real.log (q^2+c^2)+q*(2*q/(q^2+c^2))) q:=
    (hasDerivAt_id q).mul E
  have Y:= (hasDerivAt_id q).mul (Real.hasDerivAt_log Q.ne')
  have Z:= (Real.hasDerivAt_arctan (q/c)).comp q ((hasDerivAt_id q).div_const c)
  convert (X.sub (Y.const_mul 2)).add (Z.const_mul (2*c)) using 1
  · funext x;unfold primitive;simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Function.comp_apply,id_eq] <;> ring
  · rw [log_split c q Q]
    simp only [id_eq]
    field_simp [C.ne',Q.ne',N]
    ring

lemma poleLog_bound(c q:ℝ)(Q:0<q):0≤q*poleLog c q ∧ q*poleLog c q≤c^2/q:=by
  refine ⟨mul_nonneg Q.le (poleLog_nonneg _ _),?_⟩
  have H:=Real.log_le_sub_one_of_pos (show 0<1+c^2/q^2 by positivity)
  calc
    q*poleLog c q≤q*((1+c^2/q^2)-1):=mul_le_mul_of_nonneg_left H Q.le
    _=c^2/q:=by field_simp [Q.ne'] <;> ring

lemma log_top(c:ℝ):Tendsto (fun q:ℝ=>q*poleLog c q) atTop (𝓝 0):=by
  have H:Tendsto (fun q:ℝ=>c^2/q) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (c^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q;exact (poleLog_bound c q Q).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q;exact (poleLog_bound c q Q).2
lemma primitive_top(c:ℝ)(C:0<c):Tendsto (primitive c) atTop (𝓝 (π*c)):=by
  have A:Tendsto (fun q:ℝ=>q/c) atTop atTop:=tendsto_id.atTop_div_const C
  have B: Tendsto (fun q:ℝ=>Real.arctan (q/c)) atTop (𝓝 (π/2)):=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp A
  have H: Tendsto (fun q:ℝ=>q*poleLog c q+2*c*Real.arctan (q/c)) atTop (𝓝 (0+2*c*(π/2))):=(log_top c).add (B.const_mul (2*c))
  rw [show 0+2*c*(π/2)=π*c by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q
  rw [log_split c q Q]
  unfold primitive
  ring

theorem actual_pole_integrable(c:ℝ)(C:0<c):IntegrableOn (poleLog c) (Ioi 0):=
  integrableOn_Ioi_deriv_of_nonneg (primitive_cont c C).continuousAt.continuousWithinAt
    (fun q Q=>primitive_D C Q) (fun q _=>poleLog_nonneg _ _) (primitive_top c C)
theorem actual_pole_energy(c:ℝ)(C:0<c):
    (∫q in Ioi (0:ℝ),poleLog c q/(2*π))=c/2:=by
  rw [integral_div,integral_Ioi_of_hasDerivAt_of_nonneg (a:=(0:ℝ))
      (primitive_cont c C).continuousAt.continuousWithinAt (fun q Q=>primitive_D C Q)
      (fun q _=>poleLog_nonneg _ _) (primitive_top c C),primitive_zero,sub_zero]
  field_simp [Real.pi_ne_zero]

#print axioms actual_pole_integrable
#print axioms actual_pole_energy
end AdS5CFT4.Localization.BoundaryDressing
