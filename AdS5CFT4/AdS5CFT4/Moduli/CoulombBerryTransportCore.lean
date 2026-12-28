import AdS5CFT4.Moduli.CoulombBerryFrame
/-! Exact parallel transport of the actual normalized positive
eigenframe around one closed great circle. No adiabatic
evolution theorem is assumed or concluded. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Real
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

def transport (K:M4)(t:ℝ):M4:=cos (t/2) • (1:M4)-sin (t/2) • K
def transportD (K:M4)(t:ℝ):M4:=(-sin (t/2)/2) • (1:M4)-(cos (t/2)/2) • K

theorem transport_ODE {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(t:ℝ):
    transportD (leftMaurer n v) t=
      -((1/2:ℂ) • leftMaurer n v*transport (leftMaurer n v) t):=by
  unfold transportD transport
  have R (a:ℝ)(A:M4):a • A=(a:ℂ) • A:=rfl
  simp only [R,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    K_square hn hv orth,smul_smul,smul_neg]
  push_cast
  module

theorem transport_initial (K:M4):transport K 0=1:=by simp [transport]
theorem transport_end (K:M4):transport K (2*Real.pi)= -1:=by
  unfold transport
  rw [show (2*Real.pi)/2=Real.pi by ring]
  simp

theorem actual_frame_loop (n v:E6):circleFrame n v (2*Real.pi)=circleFrame n v 0:=by
  unfold circleFrame circleDir
  simp

theorem actual_holonomy (n v:E6):
    circleFrame n v (2*Real.pi)*transport (leftMaurer n v) (2*Real.pi)=
      -(circleFrame n v 0*transport (leftMaurer n v) 0):=by
  rw [actual_frame_loop,transport_end,transport_initial]
  simp

#print axioms transport_ODE
#print axioms actual_holonomy
end AdS5CFT4.Moduli.YukawaWinding.Berry
