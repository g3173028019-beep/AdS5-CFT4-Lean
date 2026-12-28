import AdS5CFT4.Gauge.NonlinearFGGeometry
/-! Genuine derivative of the radial matrix connection B=½g⁻¹g′−I/z,
from actual ordinary component jets and the true inverse
identity on a neighborhood. No commuting assumption on g,g′.
Substitute this into the original coordinate Ricci contraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open scoped BigOperators Topology
theorem actual_matrix_mul_jet {A G:ℝ→M}{z:ℝ}{Ad Gd:M}
    (a:∀i j:I,HasDerivAt (fun t=>A t i j) (Ad i j) z)
    (g:∀i j:I,HasDerivAt (fun t=>G t i j) (Gd i j) z)(i j:I):
    HasDerivAt (fun t=>(A t*G t) i j) ((Ad*G z+A z*Gd) i j) z:=by
  have D:=HasDerivAt.fun_sum (u:=univ) (fun (k:I) _=>(a i k).mul (g k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib,Pi.mul_apply] using D
theorem true_inverse_derivative {A G:ℝ→M}{z:ℝ}{Ad Gd:M}
    (a:∀i j:I,HasDerivAt (fun t=>A t i j) (Ad i j) z)
    (g:∀i j:I,HasDerivAt (fun t=>G t i j) (Gd i j) z)
    (E:∀ᶠ t in 𝓝 z,A t*G t=1)(F:G z*A z=1):Ad= -(A z*Gd*A z):=by
  have J:Ad*G z+A z*Gd=0:=by
    ext i j
    have D:HasDerivAt (fun t=>(A t*G t) i j) 0 z:=
      (hasDerivAt_const z ((1:M) i j)).congr_of_eventuallyEq (E.mono (fun t e=>congrArg (fun B:M=>B i j) e))
    exact (actual_matrix_mul_jet a g i j).unique D
  have Q:=congrArg (fun B:M=>B*A z) J
  simp only [add_mul,Matrix.zero_mul,mul_assoc,F,mul_one] at Q
  exact eq_neg_of_add_eq_zero_left (by simpa only [mul_assoc] using Q)
def Bder(z:ℝ)(A D DD:M):M:=(1/2:ℝ)•(A*DD-(A*D)*(A*D))+(1/z^2)•1
theorem actual_Bder {z:ℝ}(zp:0<z){A G D:ℝ→M}{Ad DD:M}
    (aj:∀i j:I,HasDerivAt (fun t=>A t i j) (Ad i j) z)
    (gj:∀i j:I,HasDerivAt (fun t=>G t i j) (D z i j) z)
    (dj:∀i j:I,HasDerivAt (fun t=>D t i j) (DD i j) z)
    (E:∀ᶠ t in 𝓝 z,A t*G t=1)(F:G z*A z=1)(i j:I):
    HasDerivAt (fun t=>Bz t (A t) (D t) i j) (Bder z (A z) (D z) DD i j) z:=by
  have J:=actual_matrix_mul_jet aj dj i j
  have H:=true_inverse_derivative aj gj E F
  rw [H] at J
  have V:HasDerivAt (fun t:ℝ=>1/t) (-1/z^2) z:=by
    apply ((hasDerivAt_const z (1:ℝ)).fun_div (hasDerivAt_id z) zp.ne').congr_deriv;simp
  unfold Bz Bder
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
  apply ((J.const_mul (1/2)).sub (V.mul_const ((1:M) i j))).congr_deriv
  rw [Matrix.neg_mul,neg_add_eq_sub]
  simp only [mul_assoc,Matrix.sub_apply]
  ring
theorem trace_B(z:ℝ)(A D:M):(Bz z A D).trace=(A*D).trace/2-4/z:=by
  unfold Bz
  simp [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul];ring
theorem trace_Bder(z:ℝ)(A D DD:M):
    (Bder z A D DD).trace=((A*DD).trace-((A*D)*(A*D)).trace)/2+4/z^2:=by
  unfold Bder
  simp [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul];ring
theorem trace_Bsq(z:ℝ)(A D:M):((Bz z A D)*(Bz z A D)).trace=
    ((A*D)*(A*D)).trace/4-(A*D).trace/z+4/z^2:=by
  unfold Bz
  simp only [sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_smul,one_mul,mul_one,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  norm_num
  ring
theorem actual_radial_Einstein_excess {z:ℝ}(zp:0<z)(G A D DD:M)(DX:I→M)
    (E:A*G=1)(sym:∀a b,G a b=G b a)(symD:∀a b,D a b=D b a)(symDX:∀p a b,DX p a b=DX p b a):
    originalRicZZ z G A D DX (Bder z A D DD)+4/z^2=
      -((A*(DD-(1/z)•D)).trace)/2+((A*D)*(A*D)).trace/4:=by
  rw [actual_original_RicZZ zp G A D DX _ E sym symD symDX,trace_B,trace_Bder,trace_Bsq]
  simp only [mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  field_simp [zp.ne']
  <;>ring
#print axioms true_inverse_derivative
#print axioms actual_Bder
#print axioms actual_radial_Einstein_excess
end AdS5CFT4.Gauge.NonlinearFG
