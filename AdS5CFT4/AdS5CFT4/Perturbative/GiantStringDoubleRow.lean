import AdS5CFT4.Perturbative.GiantStringBoundaryLax
import AdS5CFT4.Perturbative.StringDoubleRowTransport

/-! Genuine classical bosonic sphere-sector integrability of the
maximal giant open string, complementary to the independently
checked one-loop finite-color projected scalar scattering (planar).
The actual worldsheet on-shell flat pair and two boundary
stationarity conditions determine the two reflected ordered
transports. The resulting trace conservation is not a postulate
about a double-row matrix, nor an assertion about full IIB GS. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.GiantBoundary
open Matrix Complex AdS5CFT4.Moduli.IIB
open scoped Matrix.Norms.Operator

theorem actual_giant_double_row(X:Sheet 6)(O:onQuadric (fun _=>1) 1 X)
    (E:EL (fun _=>1) X)(Sm:Smooth X){z:ℂ}(Z:1-z^2≠0){R:ℝ}(R0:0≤R)
    (B0:boundary X 0)(BR:boundary X R)(m:ℕ)(t u:ℝ):
    let P:=physicalPair (fun _=>1) (by norm_num: (1:ℝ)≠0) X O (fun _=>one_ne_zero) E Sm Z
    let Q:=physicalPair (fun _=>1) (by norm_num: (1:ℝ)≠0) X O (fun _=>one_ne_zero) E Sm
      (show 1-(-z)^2≠0 by rwa [neg_sq])
    (Closed.doubleRow P Q R involution involution t^m).trace=
      (Closed.doubleRow P Q R involution involution u^m).trace:=by
  dsimp only
  let P:=physicalPair (fun _=>1) (by norm_num:(1:ℝ)≠0) X O (fun _=>one_ne_zero) E Sm Z
  let Q:=physicalPair (fun _=>1) (by norm_num:(1:ℝ)≠0) X O (fun _=>one_ne_zero) E Sm
      (show 1-(-z)^2≠0 by rwa [neg_sq])
  have H(t:ℝ):involution*Q.a t 0=P.a t 0*involution:=time_Lax_reflection X O 0 B0 t z
  have J(t:ℝ):Q.a t R*involution=involution*P.a t R:=by
    have T:=time_Lax_reflection X O R BR t (-z)
    rw [neg_neg] at T
    exact T.symm
  exact Closed.double_row_traces P Q R0 involution involution H J traceR
    (fun A B=>Matrix.trace_mul_comm A B) m t u

#print axioms actual_giant_double_row
end AdS5CFT4.Perturbative.StringLax.GiantBoundary
