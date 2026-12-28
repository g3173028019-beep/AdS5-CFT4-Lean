import AdS5CFT4.Gauge.GPPZVectorAction
import AdS5CFT4.Moduli.RGGPPZTensorNormLimit
/-! Actual transverse vector modes, not a massless scalar presumed to be
a physical particle. For the measured mass m_B²=−2A″, the *original*
Maxwell-Proca action yields B″+2A′B′+(q e^−2A−m_B²)B=0.
The explicit intertwiner B=e^{2A} f′ is verified on the existing
true TT radial polynomials (hep-th/0009156v3 eqs.73–74). -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZVector
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology Interval

def vec(n:ℕ)(L u:ℝ):ℝ:=exp (2*warp L u)*Tensor.radial1 n L u
def vec1(n:ℕ)(L u:ℝ):ℝ:= -2*D L u*vec n L u-Tensor.ω n L^2*Tensor.radial n L u
def vec2(n:ℕ)(L u:ℝ):ℝ:= -2*DD L u*vec n L u-2*D L u*vec1 n L u-Tensor.ω n L^2*Tensor.radial1 n L u

theorem vector_measured_first {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    HasDerivAt (vec n L) (vec1 n L u) u:=by
  have J:=(((warp_jet lp up).const_mul 2).exp).mul (Tensor.radial1_jet n L u)
  apply J.congr_deriv
  have E:exp (2*warp L u)*exp (-2*warp L u)=1:=by rw [←exp_add,show 2*warp L u+(-2*warp L u)=0 by ring,exp_zero]
  have H:=Tensor.actual_radial_equation lp up n
  unfold vec1 vec
  linear_combination exp (2*warp L u)*H-Tensor.ω n L^2*Tensor.radial n L u*E

theorem vector_measured_second {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    HasDerivAt (vec1 n L) (vec2 n L u) u:=by
  convert ((((D_jet lp up).mul (vector_measured_first lp up n)).const_mul (-2)).sub
    ((Tensor.radial_jet n L u).const_mul (Tensor.ω n L^2))) using 1
  · funext t;unfold vec1;simp only [Pi.mul_apply,Pi.sub_apply];ring
  · unfold vec2;ring

theorem selected_proca_wave {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    vec2 n L u+2*D L u*vec1 n L u+
      (Tensor.ω n L^2*exp (-2*warp L u)-mass L u)*vec n L u=0:=by
  rw [(actual_higgs_mass lp up).1]
  unfold vec2 vec
  have E:exp (-2*warp L u)*exp (2*warp L u)=1:=by rw [←exp_add,show -2*warp L u+2*warp L u=0 by ring,exp_zero]
  linear_combination Tensor.ω n L^2*Tensor.radial1 n L u*E

theorem original_radial_flux_equation {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    deriv (fun s=>exp (2*warp L s)*vec1 n L s) u+
      (Tensor.ω n L^2-exp (2*warp L u)*mass L u)*vec n L u=0:=by
  rw [((((warp_jet lp up).const_mul 2).exp).fun_mul (vector_measured_second lp up n)).deriv]
  have H:=selected_proca_wave lp up n
  have E:exp (2*warp L u)*exp (-2*warp L u)=1:=by rw [←exp_add,show 2*warp L u+(-2*warp L u)=0 by ring,exp_zero]
  linear_combination exp (2*warp L u)*H-Tensor.ω n L^2*vec n L u*E

/-- Compact form and regularity: B vanishes at the IR endpoint, and
B/Z² has finite UV limit, so the original gauge source is zero. -/
def compact(n:ℕ)(L v:ℝ):ℝ:=2/L*v*Tensor.mode1 n v

theorem actual_compact {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    vec n L u=compact n L (gap L u):=by
  rw [vec,(Tensor.exp_warp lp up).2]
  unfold Tensor.radial1 compact
  field_simp [(z_pos L u).ne',lp.ne'] <;>ring

theorem actual_vector_IR {L:ℝ}(lp:0<L)(n:ℕ):
    Tendsto (vec n L) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:Continuous (compact n L):=by unfold compact Tensor.mode1;fun_prop
  have T:=C.continuousAt.tendsto.comp (Tensor.gap_IR L)
  have t0:compact n L 0=0:=by simp [compact]
  rw [t0] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with u (up:0<u)
  exact (actual_compact lp up n).symm

theorem actual_vector_UV {L:ℝ}(lp:0<L)(n:ℕ):
    Tendsto (fun u=>vec n L u/(Z L u)^2) atTop
      (𝓝 (-4/L*(Tensor.p n).eval 1)):=by
  let P:=fun v:ℝ=>2/L*v*(-2*(Tensor.p n).eval v+(1-v)*(Tensor.p n).derivative.eval v)
  have C:Continuous P:=by unfold P;fun_prop
  have T:=C.continuousAt.tendsto.comp (Tensor.gap_UV lp)
  have e:P 1= -4/L*(Tensor.p n).eval 1:=by unfold P;ring
  rw [e] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
  rw [actual_compact lp up]
  unfold compact Tensor.mode1 P
  simp only [Function.comp_apply]
  have h:1-gap L u=Z L u^2:=by unfold gap;ring
  rw [h];field_simp [(z_pos L u).ne',lp.ne'] <;>ring

#print axioms original_radial_flux_equation
#print axioms actual_vector_IR
#print axioms actual_vector_UV
end AdS5CFT4.Gauge.GPPZVector
