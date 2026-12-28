import AdS5CFT4.Gauge.FluidHorizonRiccati
import AdS5CFT4.Gauge.KKNonlinearTDetJet
/-! Actual area rate of the transported horizon screen, with original
Gram JᵀJ and area density sqrt(det Gram)/(4G). Reuse the previously
checked dimension-generic determinant Jacobi linear jet and bind it
to arbitrary physical screen curves, not only polynomial test paths. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real Matrix
open scoped BigOperators
def tripleD(A D:Mat)(i j k l m n:Sp):ℝ:=
    D i j*A k l*A m n+A i j*D k l*A m n+A i j*A k l*D m n
def detD(A D:Mat):ℝ:=
    tripleD A D 0 0 1 1 2 2-tripleD A D 0 0 1 2 2 1-
    tripleD A D 0 1 1 0 2 2+tripleD A D 0 1 1 2 2 0+
    tripleD A D 0 2 1 0 2 1-tripleD A D 0 2 1 1 2 0
theorem actual_det_curve {F:ℝ→Mat}{D:Mat}{t:ℝ}(H:MatJet F D t):
    HasDerivAt (fun s=>(F s).det) (detD (F t) D) t:=by
  have P(i j k l m n:Sp):HasDerivAt (fun s=>F s i j*F s k l*F s m n) (tripleD (F t) D i j k l m n) t:=by
    apply (((H i j).fun_mul (H k l)).fun_mul (H m n)).congr_deriv
    unfold tripleD
    ring
  unfold detD
  simp_rw [Matrix.det_fin_three]
  exact (((((P 0 0 1 1 2 2).sub (P 0 0 1 2 2 1)).sub (P 0 1 1 0 2 2)).add
    (P 0 1 1 2 2 0)).add (P 0 2 1 0 2 1)).sub (P 0 2 1 1 2 0)
theorem detD_Jacobi(A D:Mat)(N:A.det≠0):
    detD A D=A.det*(A⁻¹*D).trace:=by
  have P:MatJet (fun s:ℝ=>A+s•D) D 0:=by
    intro i j
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (D i j)).const_add (A i j)
  have Q:=actual_det_curve P
  norm_num at Q
  exact Q.unique (KKNonAbelian.actual_jacobi_matrix_jet A D N)
def transportedArea(G:ℝ)(J:ℝ→Mat)(t:ℝ):ℝ:=sqrt (( (J t)ᵀ * J t).det)/(4*G)
theorem actual_area_rate {G t:ℝ}{J Jdot K:ℝ→Mat}(H:MatJet J (Jdot t) t)(dp:0<(J t).det)
    (invL:K t*J t=1):
    HasDerivAt (transportedArea G J)
      (transportedArea G J t*(opticalMap Jdot K t).trace) t:=by
  have P:=actual_det_curve H
  rw [detD_Jacobi (J t) (Jdot t) dp.ne'] at P
  have K0:(J t)⁻¹=K t:=Matrix.inv_eq_left_inv invL
  unfold transportedArea
  simp_rw [Matrix.det_mul,Matrix.det_transpose,←pow_two]
  have S:=P.fun_pow 2
  have T:HasDerivAt (fun s=>sqrt ((J s).det^2))
      (2*(J t).det*((J t).det*((J t)⁻¹*Jdot t).trace)/(2*sqrt ((J t).det^2))) t:=by
    convert S.sqrt (pow_ne_zero _ dp.ne') using 1
    norm_num
  apply (T.div_const (4*G)).congr_deriv
  rw [sqrt_sq dp.le,K0,Matrix.trace_mul_comm (K t),show opticalMap Jdot K t=Jdot t*K t by rfl]
  field_simp [dp.ne']
  <;>ring
#print axioms actual_area_rate
end AdS5CFT4.Gauge.FluidHorizon
