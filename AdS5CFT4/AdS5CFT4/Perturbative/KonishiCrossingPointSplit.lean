import AdS5CFT4.Perturbative.KonishiCrossingGamma
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The regulated equal-dimension two-point readout at the Konishi
extremal pole, arXiv:1410.4746v3 Eq.(3.3–3.9). Use the literal
conformal distance powers and subtract the matched pole with the
same smooth residue factor (finite subtraction convention stated).
Taking the point split small relative to r before retaining its
singular part is the source approximation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real Filter Set
open scoped Topology

theorem exp_difference_jet (a b : ℝ) :
    Tendsto (fun e=>(exp (e*a)-exp (e*b))/e) (𝓝[≠] (0:ℝ)) (𝓝 (a-b)) := by
  have A : HasDerivAt (fun e:ℝ=>exp (e*a)) a 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const a).exp using 1 <;>simp
  have B : HasDerivAt (fun e:ℝ=>exp (e*b)) b 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const b).exp using 1 <;>simp
  have H:HasDerivAt (fun e:ℝ=>exp (e*a)-exp (e*b)) (a-b) 0:=A.sub B
  have T:=H.tendsto_slope
  apply T.congr'
  exact Eventually.of_forall (fun e=>by simp [slope,div_eq_mul_inv,mul_comm])

def splitFinite (r eps mu e : ℝ) :=
  (exp (e*(2*log r-log eps))-exp (e*(-log mu)))/e+
  log (eps*mu)*exp (e*(2*log r+log mu))

theorem split_log_limit {r eps mu : ℝ} (hr : 0<r) (he : 0<eps) (hm : 0<mu) :
    Tendsto (splitFinite r eps mu) (𝓝[≠] (0:ℝ)) (𝓝 (2*log (r*mu))) := by
  have A:=exp_difference_jet (2*log r-log eps) (-log mu)
  have T : Tendsto (fun e:ℝ=>e*(2*log r+log mu)) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    have H:Tendsto (fun e:ℝ=>e) (𝓝[≠] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using H.mul_const (2*log r+log mu)
  have B:= ((continuous_exp.continuousAt (x:=0)).tendsto.comp T).const_mul (log (eps*mu))
  simp only [exp_zero,mul_one,Function.comp_def] at B
  have R:=A.add B
  rwa [show 2*log r-log eps-(-log mu)+log (eps*mu)=2*log (r*mu) by
    rw [log_mul he.ne' hm.ne',log_mul hr.ne' hm.ne']; ring] at R

/-- The measured finite part includes the actual residue coefficient
from the string-vertex/Gamma kernel, not an arbitrary log ansatz. -/
theorem physical_cross_log {J N r eps mu : ℝ} (hj : 1<J) (hn : 0<N)
    (hr : 0<r) (he : 0<eps) (hm : 0<mu) :
    Tendsto (fun e=>regular J N e*splitFinite r eps mu e)
      (𝓝[≠] (0:ℝ)) (𝓝 ((sqrt 2*J^2/(N*sqrt (2*J-1)))*(2*log (r*mu)))) := by
  have E:Tendsto (regular J N) (𝓝 0) (𝓝 (regular J N 0)):=(regular_cont hj hn).tendsto
  rw [exact_residue_coefficient hj hn] at E
  exact (E.mono_left nhdsWithin_le_nhds).mul (split_log_limit hr he hm)

/-- Ordinary non-coincident three-point shape after matching the
pole to the double-trace factorized term: a finite logarithm,
rather than a new unbounded three-point coefficient. -/
theorem physical_threepoint_finite {J N d : ℝ} (hj : 1<J) (hn : 0<N) :
    Tendsto (fun e=>regular J N e*((exp (e*d)-1)/e))
      (𝓝[≠] (0:ℝ)) (𝓝 ((sqrt 2*J^2/(N*sqrt (2*J-1)))*d)) := by
  have E:Tendsto (regular J N) (𝓝 0) (𝓝 (regular J N 0)):=(regular_cont hj hn).tendsto
  rw [exact_residue_coefficient hj hn] at E
  have H:=exp_difference_jet d 0
  simp only [mul_zero,exp_zero,sub_zero] at H
  exact (E.mono_left nhdsWithin_le_nhds).mul H

#print axioms physical_cross_log
#print axioms physical_threepoint_finite
end AdS5CFT4.Perturbative.KonishiCrossing
