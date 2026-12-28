import AdS5CFT4.Protected.NormalLinearIsometry
import AdS5CFT4.Protected.AdjointGaussian

/-! Exact integration of the unique short-short complex adjoint
propagator: Tr(XA) Tr(X† B) becomes Tr(AB) in the actual
N² independent Gaussian probability law. The other factors A,B
may be arbitrary fixed complex matrices. In particular A=Y^r,
B=Z^q gives the merged cyclic flavor word, with no planar
assumption and no fitted trace-count coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix Finset MvPolynomial MeasureTheory
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate

abbrev Mat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev Edge(N:ℕ):=Fin N×Fin N
abbrev P(N:ℕ):=MvPolynomial (Edge N) ℂ

def readMatrix(N:ℕ)(X:Edge N→ℂ):Mat N:=fun i j=>X (i,j)
def linearTrace{N:ℕ}(A:Mat N):P N:=∑e:Edge N,C (A e.2 e.1)*X e

lemma eval_linearTrace{N:ℕ}(A:Mat N)(z:Edge N→ℂ):
 eval z (linearTrace A)=Matrix.trace (readMatrix N z*A):=by
 simp [linearTrace,map_sum,map_mul,eval_C,eval_X,Fintype.sum_prod_type,Matrix.trace,
  Matrix.diag_apply,Matrix.mul_apply,readMatrix,mul_comm]

lemma coordinate_pair{N:ℕ}(i j:Edge N):
 Gaussian.inner (X i:P N) (X j)=if i=j then 1 else 0:=by
 rw [←mul_one (X i:P N),actual_adjoint]
 by_cases h:i=j
 · subst j;simp [pderiv_X,Gaussian.inner,Pi.single_apply]
 · simp [pderiv_X,Gaussian.inner,Pi.single_apply,h,Ne.symm h]

theorem exact_linear_pair{N:ℕ}(A B:Mat N):
 Gaussian.inner (linearTrace Bᴴ) (linearTrace A)=Matrix.trace (A*B):=by
 unfold linearTrace
 rw [inner_sum_left]
 simp_rw [inner_sum_right,inner_scalarL,inner_scalarR,coordinate_pair]
 have E(e f:Edge N):conj (Bᴴ e.2 e.1)*(A f.2 f.1*(if e=f then 1 else 0))=
  if e=f then B e.1 e.2*A e.2 e.1 else 0:=by
  by_cases h:e=f
  · subst f;simp [Matrix.conjTranspose_apply]
  · simp [h]
 simp_rw [E]
 have H(e:Edge N):(∑f:Edge N,if e=f then B e.1 e.2*A e.2 e.1 else 0)=B e.1 e.2*A e.2 e.1:=by
  rw [sum_eq_single e]
  · simp
  · intro f hf hne;simp [Ne.symm hne]
  · simp
 simp_rw [H]
 rw [Fintype.sum_prod_type,Matrix.trace_mul_comm]
 simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

lemma anti_trace_read{N:ℕ}(X:Mat N)(B:Mat N):
 conj (Matrix.trace (X*Bᴴ))=Matrix.trace (Xᴴ*B):=by
 change star (Matrix.trace (X*Bᴴ))=_
 rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]

theorem actual_bridge_L1{N:ℕ}(A B:Mat N):
 Integrable (fun z:Edge N→ℂ=>Matrix.trace (readMatrix N z*A)*Matrix.trace ((readMatrix N z)ᴴ*B))
 (Gaussian.ensemble (Edge N)):=by
 have H:=Gaussian.integrable_pair (linearTrace Bᴴ) (linearTrace A)
 apply H.congr
 filter_upwards [] with z
 rw [eval_linearTrace,eval_linearTrace,anti_trace_read,mul_comm]

theorem actual_bridge{N:ℕ}(A B:Mat N):
 (∫z:Edge N→ℂ,Matrix.trace (readMatrix N z*A)*Matrix.trace ((readMatrix N z)ᴴ*B)
   ∂Gaussian.ensemble (Edge N))=Matrix.trace (A*B):=by
 rw [←exact_linear_pair]
 unfold Gaussian.inner
 apply integral_congr_ae
 filter_upwards [] with z
 rw [eval_linearTrace,eval_linearTrace,anti_trace_read,mul_comm]

theorem merged_power_word{N:ℕ}(Y Z:Mat N)(r q:ℕ):
 (∫x:Edge N→ℂ,Matrix.trace (readMatrix N x*Y^r)*Matrix.trace ((readMatrix N x)ᴴ*Z^q)
   ∂Gaussian.ensemble (Edge N))=Matrix.trace (Y^r*Z^q):=actual_bridge _ _

#print axioms actual_bridge
#print axioms merged_power_word
end AdS5CFT4.Protected.OneBridge
