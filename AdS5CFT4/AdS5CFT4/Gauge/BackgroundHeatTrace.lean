import AdS5CFT4.Gauge.BackgroundSpinTrace
import AdS5CFT4.Perturbative.AdjointBoxColor
/-! Local heat invariants on arbitrary noncommuting matrix curvature. Only the
antisymmetry in spacetime slots is required, not diagonalizability/covariant
constancy. Adjoint insertion is the already measured actual [F,·] matrix.
The heat-asymptotic theorem itself is a separate physical input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.SUSY.SchurKK
open scoped Kronecker
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev CMat (ι:Type*):=Matrix ι ι ℂ
def curvNorm (Ω:V→V→CMat ι):ℂ:=∑i,∑j,trace (Ω i j*Ω i j)
def ev (Ω:V→V→CMat ι):Matrix (V×ι) (V×ι) ℂ:=fun u v=>2*Ω u.1 v.1 u.2 v.2
def es (Ω:V→V→CMat ι):Matrix (Spin×ι) (Spin×ι) ℂ:=
    (1/2:ℂ) • (∑i:V,∑j:V,(g i*g j) ⊗ₖ Ω i j)
def field2 {σ:Type*}[Fintype σ][DecidableEq σ](Ω:V→V→CMat ι):ℂ:=
    ∑i,∑j,trace (((1:CMat σ) ⊗ₖ Ω i j)*((1:CMat σ) ⊗ₖ Ω i j))
theorem connection_trace {σ:Type*}[Fintype σ][DecidableEq σ](Ω:V→V→CMat ι):
    field2 (σ:=σ) Ω=(Fintype.card σ:ℂ)*curvNorm Ω:=by
  simp [field2,curvNorm,←Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.trace_one,Finset.mul_sum]

theorem vector_trace (Ω:V→V→CMat ι)(H:∀i j, Ω j i= -Ω i j):
    trace (ev Ω*ev Ω)= -4*curvNorm Ω:=by
  simp only [trace,diag,Matrix.mul_apply,ev,Fintype.sum_prod_type,curvNorm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  rw [H i j,Matrix.neg_apply]
  ring

theorem skew_diagonal (Ω:V→V→CMat ι)(H:∀i j, Ω j i= -Ω i j)(i:V):Ω i i=0:=by
  ext a b
  have E:=congrArg (fun M:CMat ι=>M a b) (H i i)
  simp only [Matrix.neg_apply] at E
  simp only [Matrix.zero_apply]
  linear_combination E/2

theorem spin_pair (Ω:V→V→CMat ι)(i j k l:V):
    trace (((g i*g j) ⊗ₖ Ω i j)*((g k*g l) ⊗ₖ Ω k l))=
      4*((δ i j*δ k l-δ i k*δ j l+δ i l*δ j k)*trace (Ω i j*Ω k l)):=by
  rw [←Matrix.mul_kronecker_mul,Matrix.trace_kronecker,←mul_assoc (g i*g j),four_trace];ring

theorem contracted_spin (Ω:V→V→CMat ι)(H:∀i j, Ω j i= -Ω i j)(i j:V):
    (∑k:V,∑l:V,(δ i j*δ k l-δ i k*δ j l+δ i l*δ j k)*trace (Ω i j*Ω k l))=
      -2*trace (Ω i j*Ω i j):=by
  have T(u v:V):trace (Ω u v*Ω v u)= -trace (Ω u v*Ω u v):=by
    rw [H u v,mul_neg,Matrix.trace_neg]
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,δ,skew_diagonal Ω H,T] <;>ring

theorem spin_trace (Ω:V→V→CMat ι)(H:∀i j, Ω j i= -Ω i j):
    trace (es Ω*es Ω)= -2*curvNorm Ω:=by
  unfold es curvNorm
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp_rw [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,spin_pair]
  simp_rw [←Finset.mul_sum,contracted_spin Ω H]
  ring_nf
  simp_rw [Finset.sum_neg_distrib,←Finset.sum_mul]
#print axioms connection_trace
#print axioms vector_trace
#print axioms spin_trace
end AdS5CFT4.Gauge.Background
