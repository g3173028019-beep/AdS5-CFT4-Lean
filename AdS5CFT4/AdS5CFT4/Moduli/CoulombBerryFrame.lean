import AdS5CFT4.Moduli.CoulombBerryCircle
/-! Actual differentiable frame and anti-Hermitian Berry
connection of the selected positive W fermion eigenspace. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Real
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

def circleFrame (n v:E6)(t:ℝ):Frame:=positiveFrame (massMap (circleDir n v t))
def tangentFrame (n v:E6)(t:ℝ):Frame:=amp • vstack (massMap (circleTangent n v t)) 0

theorem circle_frame_expansion (n v:E6)(t:ℝ):
    circleFrame n v t=cos t • (amp • vstack (massMap n) 0)+
      sin t • (amp • vstack (massMap v) 0)+amp • vstack 0 (1:M4):=by
  unfold circleFrame positiveFrame
  rw [circle_mass]
  ext i j
  cases i <;>simp [Matrix.smul_apply,smul_eq_mul,Complex.real_smul] <;>ring

theorem tangent_frame_expansion (n v:E6)(t:ℝ):
    tangentFrame n v t=(-sin t) • (amp • vstack (massMap n) 0)+
      cos t • (amp • vstack (massMap v) 0):=by
  unfold tangentFrame
  rw [tangent_mass]
  ext i j
  cases i <;>simp [Matrix.smul_apply,smul_eq_mul,Complex.real_smul] <;>ring

theorem actual_frame_deriv (n v:E6)(t:ℝ):
    HasDerivAt (circleFrame n v) (tangentFrame n v t) t:=by
  rw [show circleFrame n v=(fun x:ℝ=>cos x • (amp • vstack (massMap n) 0)+
      sin x • (amp • vstack (massMap v) 0)+amp • vstack 0 (1:M4)) from
    funext (circle_frame_expansion n v),tangent_frame_expansion]
  exact (((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)).add_const _

theorem actual_circle_connection {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)
    (orth:inner ℝ n v=0)(t:ℝ):
    (circleFrame n v t)ᴴ*deriv (circleFrame n v) t=(1/2:ℂ) • leftMaurer n v:=by
  rw [(actual_frame_deriv n v t).deriv]
  unfold circleFrame tangentFrame positiveFrame
  rw [Matrix.conjTranspose_smul,amp_star,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,amp_square,stack_gram]
  simp only [Matrix.mul_zero,add_zero,circle_maurer hn hv orth]

theorem circle_frame_metric {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(t:ℝ):
    (circleFrame n v t)ᴴ*circleFrame n v t=1:=
  positive_metric (circle_norm hn hv orth t)

#print axioms actual_frame_deriv
#print axioms actual_circle_connection
end AdS5CFT4.Moduli.YukawaWinding.Berry
