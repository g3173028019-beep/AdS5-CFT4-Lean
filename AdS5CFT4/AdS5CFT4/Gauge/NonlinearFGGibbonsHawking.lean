import AdS5CFT4.Gauge.NonlinearFGVolume
import AdS5CFT4.Gauge.NonlinearFGRadialLimit
/-! The original FG Gibbons–Hawking density contains no extra
order-z⁰ logarithm after its power subtraction: the true trace
ell=0 equation is essential. For outward-or-inward choice
flip the overall sign only. In unit radius, K=−4+z tr(g⁻¹g′)/2
for the chosen positive z normal, independently checked via
the actual Γ^i_zj. This separates the universal bulk log from
possible finite local boundary terms. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Set
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (plain_square_limit)
open scoped Topology BigOperators
def Ktrace(h k ell:M)(z:ℝ):ℝ:=(gInv h k ell z*DPath h k ell z).trace
theorem actual_Ktrace_first(h k ell:M)(L:ell.trace=0):
    Tendsto (fun z=>(Ktrace h k ell z-2*h.trace)/z^2) (𝓝[>] (0:ℝ))
      (𝓝 (4*k.trace-2*(h*h).trace)):=by
  have T:=trace_mul_limit (gInv_offset_limit h k ell) (DPath_limit h k ell)
  simp only [Matrix.neg_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_neg,smul_eq_mul] at T
  have D:=T.const_add (4*k.trace)
  have F:4*k.trace+2*(-(h*h).trace)=4*k.trace-2*(h*h).trace:=by ring
  rw [F] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  unfold Ktrace
  rw [Aoff_trace_identity zp0 h k ell (DPath h k ell z)]
  unfold Aoff DPath
  simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,L,mul_zero,add_zero]
  field_simp [zp0.ne']
  <;>ring
def GHdensity(h k ell:M)(z:ℝ):ℝ:=volume h k ell z*(-4+z^2*Ktrace h k ell z/2)/z^4
theorem actual_GH_original {z:ℝ}(zp:0<z)(h k ell:M)(gp:0<(gPath h k ell z).det):
    GHdensity h k ell z=volume h k ell z*((z:ℝ)*(Bz z (gInv h k ell z) (gD h k ell z)).trace)/z^4:=by
  unfold GHdensity Ktrace
  rw [(actual_metric_shapes h k ell z).2,trace_B]
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  field_simp [zp.ne'];ring
theorem no_GH_log(h k ell:M)(L:ell.trace=0):
    Tendsto (fun z=>GHdensity h k ell z+4/z^4+h.trace/z^2) (𝓝[>] (0:ℝ))
      (𝓝 (-4*vFourth h k+2*k.trace-(h*h).trace+h.trace^2/2)):=by
  have A:=(true_volume_second_limit h k ell L).const_mul (-4)
  have B:=(actual_Ktrace_first h k ell L).div_const 2
  have C:=(true_volume_first_limit h k ell L).mul_const (h.trace)
  have D:=((A.add (B.mul (actual_volume_limit h k ell))).add C)
  convert D using 1
  · funext z
    by_cases zn:z=0
    · subst z;simp [GHdensity]
    · unfold GHdensity
      field_simp [zn];ring
  · ring
#print axioms actual_GH_original
#print axioms no_GH_log
end AdS5CFT4.Gauge.NonlinearFG
