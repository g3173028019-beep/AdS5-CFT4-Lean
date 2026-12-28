import AdS5CFT4.Gauge.NonlinearFGGeometry
import AdS5CFT4.Gauge.MarginalFGAction
import Mathlib.Topology.Instances.Matrix
/-! Actual radial non-diagonal metric logarithmic jet. These are
literal functions on z>0 and genuine ordinary derivatives,
including the logarithmic term. The true inverse first divided
jet is derived from its exact matrix identity near z=0.
No assumption of mutually commuting h,k,ell. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Set Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (plain_square_limit z2_log_zero)
open scoped BigOperators Topology
def gPath(h k ell:M)(z:ℝ):M:=1+z^2•h+z^4•k+(z^4*log z)•ell
def gD(h k ell:M)(z:ℝ):M:=(2*z)•h+(4*z^3)•k+(z^3*(4*log z+1))•ell
def gDD(h k ell:M)(z:ℝ):M:=(2:ℝ)•h+(12*z^2)•k+(z^2*(12*log z+7))•ell
def gInv(h k ell:M)(z:ℝ):M:=(gPath h k ell z)⁻¹
/-- First divided metric perturbation, exact on the open patch. -/
def HPath(h k ell:M)(z:ℝ):M:=h+z^2•k+(z^2*log z)•ell
def DPath(h k ell:M)(z:ℝ):M:=(2:ℝ)•h+(4*z^2)•k+(z^2*(4*log z+1))•ell
def DDPath(k ell:M)(z:ℝ):M:=(8:ℝ)•k+(8*log z+6)•ell
theorem actual_metric_jet {z:ℝ}(zp:0<z)(h k ell:M)(i j:I):
    HasDerivAt (fun t=>gPath h k ell t i j) (gD h k ell z i j) z:=by
  have L:HasDerivAt (fun t:ℝ=>t^4*log t) (z^3*(4*log z+1)) z:=by
    apply ((hasDerivAt_pow 4 z).mul (hasDerivAt_log zp.ne')).congr_deriv
    norm_num;field_simp [zp.ne'] <;>ring
  unfold gPath gD
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply ((((hasDerivAt_pow 2 z).mul_const (h i j)).const_add ((1:M) i j)).add
    ((hasDerivAt_pow 4 z).mul_const (k i j))).add (L.mul_const (ell i j)) |>.congr_deriv
  norm_num
theorem actual_metric_second_jet {z:ℝ}(zp:0<z)(h k ell:M)(i j:I):
    HasDerivAt (fun t=>gD h k ell t i j) (gDD h k ell z i j) z:=by
  have L:HasDerivAt (fun t:ℝ=>t^3*(4*log t+1)) (z^2*(12*log z+7)) z:=by
    apply ((hasDerivAt_pow 3 z).mul (((hasDerivAt_log zp.ne').const_mul 4).add_const 1)).congr_deriv
    norm_num;field_simp [zp.ne'] <;>ring
  unfold gD gDD
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply ((((hasDerivAt_id' z).const_mul 2).mul_const (h i j)).add
    (((hasDerivAt_pow 3 z).const_mul 4).mul_const (k i j))).add (L.mul_const (ell i j)) |>.congr_deriv
  norm_num <;> ring_nf <;> simp
theorem actual_metric_shapes(h k ell:M)(z:ℝ):
    gPath h k ell z=1+z^2•HPath h k ell z∧gD h k ell z=z•DPath h k ell z:=by
  constructor <;>ext i j <;>simp [gPath,HPath,gD,DPath,smul_eq_mul] <;>ring
theorem actual_metric_second_shape {z:ℝ}(zp:0<z)(h k ell:M):
    gDD h k ell z-(1/z)•gD h k ell z=z^2•DDPath k ell z:=by
  ext i j
  simp [gDD,gD,DDPath,Matrix.sub_apply,smul_eq_mul]
  field_simp [zp.ne'] <;>ring
theorem HPath_limit(h k ell:M):Tendsto (HPath h k ell) (𝓝[>] (0:ℝ)) (𝓝 h):=by
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro j
  have T:=((plain_square_limit.mul_const (k i j)).add (z2_log_zero.mul_const (ell i j))).const_add (h i j)
  simpa [HPath,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_assoc] using T
theorem DPath_limit(h k ell:M):Tendsto (DPath h k ell) (𝓝[>] (0:ℝ)) (𝓝 ((2:ℝ)•h)):=by
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro j
  have T:=((plain_square_limit.const_mul (4*k i j)).add
    (((z2_log_zero.const_mul 4).add plain_square_limit).mul_const (ell i j))).const_add (2*h i j)
  convert T using 1
  · funext z;simp [DPath,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
  · simp [smul_eq_mul]
theorem gPath_limit(h k ell:M):Tendsto (gPath h k ell) (𝓝[>] (0:ℝ)) (𝓝 (1:M)):=by
  have C:Tendsto (fun _ :ℝ=>(1:M)) (𝓝[>] 0) (𝓝 1):=tendsto_const_nhds
  have D:=C.add (plain_square_limit.smul (HPath_limit h k ell))
  simp only [zero_smul,add_zero] at D
  exact D.congr (fun z=>(actual_metric_shapes h k ell z).1.symm)
theorem gInv_limit(h k ell:M):Tendsto (gInv h k ell) (𝓝[>] (0:ℝ)) (𝓝 (1:M)):=by
  have C:ContinuousAt Inv.inv (1:M):=continuousAt_matrix_inv _ (by
    rw [show (Ring.inverse:ℝ→ℝ)=Inv.inv from funext (fun x=>Ring.inverse_eq_inv x)]
    simp only [Matrix.det_one]
    exact continuousAt_inv₀ (show (1:ℝ)≠0 from one_ne_zero))
  change Tendsto (fun z=>(gPath h k ell z)⁻¹) _ _
  simpa [Function.comp_def] using C.tendsto.comp (gPath_limit h k ell)
theorem gPath_positive(h k ell:M):∀ᶠ z in 𝓝[>] (0:ℝ),0<(gPath h k ell z).det:=by
  have C:Continuous (fun G:M=>G.det):=continuous_id.matrix_det
  have D:=C.continuousAt.tendsto.comp (gPath_limit h k ell)
  simp only [Matrix.det_one] at D
  exact D.eventually (eventually_gt_nhds zero_lt_one)
theorem gInv_offset_limit(h k ell:M):
    Tendsto (fun z=>(z^2)⁻¹•(gInv h k ell z-1)) (𝓝[>] (0:ℝ)) (𝓝 (-h)):=by
  have C:Continuous (fun p:M×M=>p.1*p.2):=continuous_mul
  have T:=(C.continuousAt.tendsto.comp ((gInv_limit h k ell).prodMk_nhds (HPath_limit h k ell))).neg
  simp only [one_mul,Function.comp_def] at T
  apply T.congr'
  filter_upwards [gPath_positive h k ell,self_mem_nhdsWithin] with z gp zp
  have zp0:0<z:=zp
  have E:gInv h k ell z*gPath h k ell z=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr gp.ne')
  rw [(actual_metric_shapes h k ell z).1,mul_add,mul_one,Matrix.mul_smul] at E
  have F:gInv h k ell z-1= -(z^2•(gInv h k ell z*HPath h k ell z)):=by
    rw [←E];simp
  rw [F,smul_neg,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ zp0.ne'),one_smul]
#print axioms actual_metric_jet
#print axioms actual_metric_second_jet
#print axioms gInv_offset_limit
end AdS5CFT4.Gauge.NonlinearFG
