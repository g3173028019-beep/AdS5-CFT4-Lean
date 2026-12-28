import AdS5CFT4.Gauge.TTTRadialVertex
/-! Actual Fefferman--Graham radial metric and extrinsic curvature
at a selected bulk point. An affine local radial metric path realizes
arbitrary h and radial derivative h_z simultaneously; no commuting
matrix ansatz. The standard Einstein--Gibbons--Hawking radial ADM
identity is used in the next module, separately from these genuine
metric/inverse/derivative computations. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Matrix Real Filter
open scoped BigOperators Topology

def radialShape (H D:M)(t z s:ℝ):M:=metric H t+(t*(s-z))•D
def induced (L z t:ℝ)(H D:M)(s:ℝ):M:=(L^2/s^2)•radialShape H D t z s
def inducedDot (L z t:ℝ)(H D:M):M:=(-2*L^2/z^3)•metric H t+(L^2/z^2*t)•D
@[simp] theorem shape_center (H D:M)(t z:ℝ):radialShape H D t z z=metric H t:=by simp [radialShape]
theorem actual_induced_jet {L z t:ℝ}(zp:0<z)(H D:M)(i j:I):
    HasDerivAt (fun s=>induced L z t H D s i j) (inducedDot L z t H D i j) z:=by
  have S:HasDerivAt (fun s=>radialShape H D t z s i j) (t*D i j) z:=by
    have P:HasDerivAt (fun s:ℝ=>t*(s-z)*D i j) (t*D i j) z:=by
      simpa using (((hasDerivAt_id' z).sub_const z).const_mul t).mul_const (D i j)
    have J:=P.const_add (metric H t i j)
    exact J
  have C:HasDerivAt (fun s:ℝ=>L^2/s^2) (-2*L^2/z^3) z:=by
    have J:=(hasDerivAt_const z (L^2)).fun_div ((hasDerivAt_id' z).pow 2) (pow_ne_zero 2 zp.ne')
    exact J.congr_deriv (by simp only [Pi.pow_apply];field_simp [zp.ne'];ring)
  have U:=C.fun_mul S
  rw [shape_center] at U
  unfold induced inducedDot
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  exact U.congr_deriv (by ring)

theorem scaled_inverse {c:ℝ}{A:M}(cn:c≠0)(hn:A.det≠0):
    (c•A)⁻¹=c⁻¹•A⁻¹:=by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ cn,one_smul]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)

def raisedK (L z t:ℝ)(H D:M):M:=(z/(2*L))•((induced L z t H D z)⁻¹*inducedDot L z t H D)
theorem actual_raised_K {L z t:ℝ}(Lp:0<L)(zp:0<z)(H D:M)(hn:(metric H t).det≠0):
    raisedK L z t H D=(-1/L)•(1:M)+(z*t/(2*L))•raisedSlope H D t:=by
  unfold raisedK induced
  rw [shape_center,scaled_inverse (div_ne_zero (pow_ne_zero 2 Lp.ne') (pow_ne_zero 2 zp.ne')) hn]
  unfold inducedDot raisedSlope inv
  simp only [Matrix.smul_mul,Matrix.mul_smul,mul_add,smul_add,smul_smul]
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)]
  congr 1 <;> apply congrArg (fun c:ℝ=>c•(_ : M)) <;>field_simp [Lp.ne',zp.ne'] <;>ring

def extrinsicInvariant (K:M):ℝ:=(K.trace)^2-(K*K).trace
theorem trace_shift (a b:ℝ)(B:M):((a•(1:M)+b•B).trace)=4*a+b*B.trace:=by
  simp only [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem square_shift (a b:ℝ)(B:M):((a•(1:M)+b•B)*(a•(1:M)+b•B)).trace=
    4*a^2+2*a*b*B.trace+b^2*(B*B).trace:=by
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem extrinsic_shape (a b:ℝ)(B:M):
    extrinsicInvariant (a•(1:M)+b•B)=12*a^2+6*a*b*B.trace+b^2*extrinsicInvariant B:=by
  unfold extrinsicInvariant
  rw [trace_shift,square_shift]
  ring

theorem actual_K_invariant {L z t:ℝ}(Lp:0<L)(zp:0<z)(H D:M)(hn:(metric H t).det≠0):
    extrinsicInvariant (raisedK L z t H D)=
      12/L^2-3*z*t/L^2*(raisedSlope H D t).trace+
      z^2*t^2/(4*L^2)*extrinsicInvariant (raisedSlope H D t):=by
  rw [actual_raised_K Lp zp H D hn,extrinsic_shape]
  field_simp [Lp.ne'] <;>ring

#print axioms actual_induced_jet
#print axioms actual_raised_K
#print axioms actual_K_invariant
end AdS5CFT4.Gauge.GravitonCubic
