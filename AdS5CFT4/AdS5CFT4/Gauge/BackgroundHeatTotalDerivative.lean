import AdS5CFT4.Gauge.BackgroundOneLoop
/-! The derivative term in the flat local heat coefficient has zero spin and
color trace pointwise. Since commutators have zero matrix trace, its covariant
second derivative cannot add a hidden bulk F² contribution. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.SUSY.SchurKK
open scoped Kronecker
variable {ι:Type*}[Fintype ι][DecidableEq ι]
theorem vector_linear(Ω:V→V→CMat ι)(H:∀i j,Ω j i= -Ω i j):trace (ev Ω)=0:=by
  simp [trace,diag,ev,Fintype.sum_prod_type,skew_diagonal Ω H]
theorem spin_linear(Ω:V→V→CMat ι)(H:∀i j,Ω j i= -Ω i j):trace (es Ω)=0:=by
  unfold es
  simp only [Matrix.trace_smul,Matrix.trace_sum,Matrix.trace_kronecker,scalar_trace]
  have E(i j:V):(4*δ i j)*trace (Ω i j)=0:=by
    by_cases h:i=j
    · subst j;simp [skew_diagonal Ω H]
    · simp [δ,h]
  simp_rw [E]
  simp
/-- Every covariant derivative is ordinary entry derivative plus commutator;
trace of a commutator vanishes. This abstract pointwise identity applies to
both color×spin and color×vector bundles independently. -/
theorem derivative_trace (D A E:CMat ι):trace (D+A*E-E*A)=trace D:=by
  rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_mul_comm E A]
  ring
#print axioms vector_linear
#print axioms spin_linear
#print axioms derivative_trace
end AdS5CFT4.Gauge.Background
