import AdS5CFT4.Gauge.NonlinearFGTangential
import AdS5CFT4.Gauge.NonlinearFGLogMetric
import AdS5CFT4.Gauge.NonlinearFGRadialLimit
/-! Leading actual tangential Einstein coefficient of the
original curved-boundary FG metric. Rewrite the singular
radial factors using actual DPath=g′/z. All remaining
matrix factors have genuine finite limits. The intrinsic
Ricci continuity and controlled omitted-field remainder
are the local regular FG assumptions, not g₂ as premise. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (plain_square_limit z2_log_zero)
open scoped Topology BigOperators
theorem actual_gDD_limit(h k ell:M):
    Tendsto (gDD h k ell) (𝓝[>] (0:ℝ)) (𝓝 ((2:ℝ)•h)):=by
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro j
  have T:=((plain_square_limit.const_mul (12*k i j)).add
    (((z2_log_zero.const_mul 12).add (plain_square_limit.const_mul 7)).mul_const (ell i j))).const_add (2*h i j)
  convert T using 1
  · funext z;simp [gDD,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
  · simp [smul_eq_mul]
def regularExcess(h k ell:M)(Ric:ℝ→M)(z:ℝ):M:=
    Ric z-(1/2:ℝ)•gDD h k ell z+
     (z^2/2)•(DPath h k ell z*gInv h k ell z*DPath h k ell z)-
     (z^2*(gInv h k ell z*DPath h k ell z).trace/4)•DPath h k ell z+
     (3/2:ℝ)•DPath h k ell z+((gInv h k ell z*DPath h k ell z).trace/2)•gPath h k ell z
theorem actual_regularization {z:ℝ}(zp:0<z)(h k ell:M)(Ric:ℝ→M):
    tangentialExcess z (gPath h k ell z) (gInv h k ell z) (gD h k ell z) (gDD h k ell z) (Ric z)=
      regularExcess h k ell Ric z:=by
  unfold tangentialExcess regularExcess
  rw [(actual_metric_shapes h k ell z).2]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_smul,smul_eq_mul]
  have E:1/2*z*z=z^2/2:=by ring
  have F:z*(z*(gInv h k ell z*DPath h k ell z).trace)/4=
      z^2*(gInv h k ell z*DPath h k ell z).trace/4:=by ring
  have G:3/(2*z)*z=3/2:=by field_simp [zp.ne']
  have K:z*(gInv h k ell z*DPath h k ell z).trace/(2*z)=
      (gInv h k ell z*DPath h k ell z).trace/2:=by field_simp [zp.ne']
  rw [G,K]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem actual_tangential_FG_limit(h k ell Ric0:M)(Ric:ℝ→M)
    (Rc:Tendsto Ric (𝓝[>] (0:ℝ)) (𝓝 Ric0)):
    Tendsto (fun z=>tangentialExcess z (gPath h k ell z) (gInv h k ell z) (gD h k ell z) (gDD h k ell z) (Ric z))
      (𝓝[>] (0:ℝ)) (𝓝 (Ric0+(2:ℝ)•h+h.trace•1)):=by
  have G:=gPath_limit h k ell
  have A:=gInv_limit h k ell
  have D:=DPath_limit h k ell
  have DD:=actual_gDD_limit h k ell
  have T:=trace_mul_limit A D
  rw [one_mul,Matrix.trace_smul,smul_eq_mul] at T
  have C:=(((Rc.sub (DD.const_smul (1/2:ℝ))).add
    ((plain_square_limit.div_const 2).smul ((D.mul A).mul D))).sub
    (((plain_square_limit.mul T).div_const 4).smul D)).add (D.const_smul (3/2:ℝ)) |>.add
      ((T.div_const 2).smul G)
  simp only [mul_zero,zero_mul,zero_div,zero_smul,add_zero,sub_zero,smul_smul] at C
  have E:Ric0-((1/2:ℝ)*2)•h+((3/2:ℝ)*2)•h+(2*h.trace/2)•(1:M)=
      Ric0+(2:ℝ)•h+h.trace•1:=by module
  rw [E] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  exact (actual_regularization (show 0<z from zp) h k ell Ric).symm
#print axioms actual_regularization
#print axioms actual_tangential_FG_limit
end AdS5CFT4.Gauge.NonlinearFG
