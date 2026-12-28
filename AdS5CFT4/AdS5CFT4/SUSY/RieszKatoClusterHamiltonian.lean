import AdS5CFT4.SUSY.RieszKatoPhysicalPath
/-! Actual effective Hamiltonian in the transported fixed cluster frame.
Its derivative is exactly the compressed physical marginal matrix:
the Kato commutator has zero compression by true spectral projection
and horizontality. No internal splitting approximation is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_commutes_H{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:contourFree H c r):
    projector H c r*H=H*projector H c r:=by
  apply rotate_injective h
  rw [rotate_mul,rotate_mul,actual_projection_entries h c r hr
    ((physical_contour_free_iff h c r).mp G),rotate_H,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

lemma actual_frame_commutes(U P₀ P H:Mat J)(UL:star U*U=1)(UR:U*star U=1)
    (T:U*P₀*star U=P)(C:P*H=H*P):
    P₀*(star U*H*U)=(star U*H*U)*P₀:=by
  have A:P₀*star U=star U*P:=by
    rw [←T]
    calc
      _=(star U*U)*P₀*star U:=by rw [UL,one_mul]
      _=_:=by noncomm_ring
  have B:U*P₀=P*U:=by rw [←T,Matrix.mul_assoc,Matrix.mul_assoc,UL,mul_one]
  calc
    _=(P₀*star U)*H*U:=by noncomm_ring
    _=star U*(P*H)*U:=by rw [A];noncomm_ring
    _=star U*(H*P)*U:=by rw [C]
    _=star U*H*(P*U):=by noncomm_ring
    _=_:=by rw [←B];noncomm_ring

lemma actual_compressed_commutator(U P₀ P H K:Mat J)(UL:star U*U=1)(UR:U*star U=1)
    (T:U*P₀*star U=P)(C:P*H=H*P)(G:P*K*P=0):
    P₀*(star U*(H*K-K*H)*U)*P₀=0:=by
  have A:P₀*star U=star U*P:=by
    rw [←T]
    calc
      _=(star U*U)*P₀*star U:=by rw [UL,one_mul]
      _=_:=by noncomm_ring
  have B:U*P₀=P*U:=by
    rw [←T]
    calc
      _=U*P₀*(star U*U):=by rw [UL,mul_one]
      _=_:=by noncomm_ring
  calc
    _=(P₀*star U)*(H*K-K*H)*(U*P₀):=by noncomm_ring
    _=star U*(P*(H*K-K*H)*P)*U:=by rw [A,B];noncomm_ring
    _=star U*((P*H)*K*P-P*K*(H*P))*U:=by noncomm_ring
    _=star U*((H*P)*K*P-P*K*(P*H))*U:=by rw [C,←C]
    _=star U*(H*(P*K*P)-(P*K*P)*H)*U:=by noncomm_ring
    _=0:=by rw [G,mul_zero,zero_mul,sub_zero,mul_zero,zero_mul]

def clusterHamiltonian(P₀:Mat J)(U H:ℝ→Mat J)(s:ℝ):Mat J:=
  P₀*(star (U s)*H s*U s)*P₀

theorem actual_cluster_H_derivative(U H:ℝ→Mat J)(P₀ P K D:Mat J)(t:ℝ)
    (dU:HasDerivAt U (K*U t) t)(dH:HasDerivAt H D t)
    (S:star K= -K)(UL:star (U t)*U t=1)(UR:U t*star (U t)=1)
    (T:U t*P₀*star (U t)=P)(C:P*H t=H t*P)(G:P*K*P=0):
    HasDerivAt (clusterHamiltonian P₀ U H) (P₀*(star (U t)*D*U t)*P₀) t:=by
  have E:HasDerivAt (fun s=>star (U s)*H s*U s)
      ((star (K*U t)*H t+star (U t)*D)*U t+star (U t)*H t*(K*U t)) t:=
    ((adjoint_derivative U _ t dU).mul dH).mul dU
  have X:((star (K*U t)*H t+star (U t)*D)*U t+star (U t)*H t*(K*U t))=
      star (U t)*D*U t+star (U t)*(H t*K-K*H t)*U t:=by rw [star_mul,S];noncomm_ring
  rw [X] at E
  have R:HasDerivAt (clusterHamiltonian P₀ U H)
      (P₀*(star (U t)*D*U t+star (U t)*(H t*K-K*H t)*U t)*P₀) t:=
    (E.const_mul P₀).mul_const P₀
  rw [mul_add,add_mul,actual_compressed_commutator (U t) P₀ P (H t) K UL UR T C G,add_zero] at R
  exact R

#print axioms actual_commutes_H
#print axioms actual_cluster_H_derivative
end AdS5CFT4.SUSY.Riesz
