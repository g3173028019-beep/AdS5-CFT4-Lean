import AdS5CFT4.Gauge.KKScalarRoundMomentJet
import AdS5CFT4.Gauge.IIBLinearMetricInverse
/-! Exact real round S5 fourth contraction for arbitrary symmetric
tracefree six-dimensional scalar direction X, independently
obtained by differentiating the true first angular moment
and genuine nonsingular inverse matrix and determinant jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Matrix Real Set MeasureTheory Filter
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)
open scoped BigOperators Topology

theorem actual_round_inverse_jet(X:Mat):
    EntryJet (fun t:ℝ=>((1:Mat)+t•X)⁻¹) (-X) 0:=by
  have H:EntryJet (fun t:ℝ=>(1:Mat)+t•X) X 0:=by
    intro i j
    simpa [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (X i j)).const_add ((1:Mat) i j)
  simpa using actual_inverse_derivative H (by simp)

theorem actual_round_trace_jet(X:Mat):
    HasDerivAt (fun t:ℝ=>((((1:Mat)+t•X)⁻¹)*X).trace) (-(X*X).trace) 0:=by
  have H:=actual_round_inverse_jet X
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(H i j).mul_const (X j i)))
  simpa [Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib] using J

theorem actual_round_fourth_moment(X:Mat)(hs:Xᵀ=X)(tr:X.trace=0):
    (∫ω:FiveSphere,(roundQ X ω)^2 ∂sphereMeasure)=π^3*(X*X).trace/24:=by
  obtain ⟨m,M,hm,hM,lo,hi⟩:=actual_warp_bounds (1:Mat) X identity_positive
  let e:ℝ:=1/(2*(M+1))
  have he:0<e:=by unfold e;positivity
  have lb:∀ω:FiveSphere,(1:ℝ)≤delta (1:Mat) (fluxPoint ω):=fun ω=>le_of_eq (identity_delta ω).symm
  have E:(fun t:ℝ=>∫ω:FiveSphere,roundM X t ω ∂sphereMeasure)=ᶠ[𝓝 0]
      fun t=>π^3*((((1:Mat)+t•X)⁻¹)*X).trace/(6*sqrt ((1:Mat)+t•X).det):=by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with t ht
    have ht':|t|<e:=by simpa [Metric.mem_ball,Real.dist_eq] using ht
    have P:=small_warp_positive (1:Mat) X (m:=1) (M:=M) (by norm_num) hM ht' lb hi
    have S:((1:Mat)+t•X)ᵀ=(1:Mat)+t•X:=by simp [Matrix.transpose_add,Matrix.transpose_smul,hs]
    exact actual_angular_tensor_moment _ X S hs P
  have A:=actual_roundM_integral_jet X
  have B:=actual_inverse_sqrt_det_jet (1:Mat) X (by simp)
  have B0:HasDerivAt (fun t:ℝ=>π^3/sqrt ((1:Mat)+t•X).det) 0 0:=by
    simpa [tr] using B
  have D:=actual_round_trace_jet X
  have J:=B0.fun_mul (D.div_const 6)
  have C:HasDerivAt (fun t:ℝ=>π^3*((((1:Mat)+t•X)⁻¹)*X).trace/(6*sqrt ((1:Mat)+t•X).det))
      (-π^3*(X*X).trace/6) 0:=by
    convert J using 1
    · funext t
      ring
    · simp [tr]
      ring
  have F:=C.congr_of_eventuallyEq E
  have Z:=A.deriv.symm.trans F.deriv
  linarith
#print axioms actual_round_trace_jet
#print axioms actual_round_fourth_moment
end AdS5CFT4.Gauge.KKNonAbelian
