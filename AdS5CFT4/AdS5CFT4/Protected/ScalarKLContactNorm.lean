import AdS5CFT4.Protected.ScalarKLCutoffLog
import AdS5CFT4.Protected.ScalarKLBulkNorm

/-! Logarithmic nonlocal term after literal integer-cutoff subtraction
in the independently normalized BF and ordinary massless AdS₅
scalar examples. Finite momentum polynomials remain arbitrary.
Overall five-dimensional kinetic factor is independent. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Filter Real
open scoped Topology
theorem BF_log(P:ℝ)(hP:0<P):
    Tendsto (fun L:ℝ=>(1/2:ℝ)*(cut 0 L P-(counter L 0).eval P)) atTop
      (𝓝 (-1/2*Real.log P)):=by
  simpa only [pow_zero,neg_div,neg_mul,mul_neg,one_mul] using (integer_log_limit 0 P hP).const_mul (1/2:ℝ)
theorem massless_log(P:ℝ)(hP:0<P):
    Tendsto (fun L:ℝ=>(1/8:ℝ)*(cut 2 L P-(counter L 2).eval P)) atTop
      (𝓝 (-(P^2)*Real.log P/8)):=by
  convert (integer_log_limit 2 P hP).const_mul (1/8:ℝ) using 1
  ring
lemma massless_cut_actual(L P:ℝ):
    (∫μ in (0:ℝ)..L,bulkDensity 4 μ/(μ+P))=cut 2 L P/8:=by
  simp_rw [massless_bulk_spectral]
  unfold cut
  have E(μ:ℝ):μ^2/8/(μ+P)=(1/8:ℝ)*(μ^2/(μ+P)):=by ring
  simp_rw [E,intervalIntegral.integral_const_mul]
  ring
#print axioms BF_log
#print axioms massless_log
#print axioms massless_cut_actual
end AdS5CFT4.Protected.ScalarKL
