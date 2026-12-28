import Mathlib
/-! # Integrate the two coordinates parallel to the planar surface in the
linearized D3 vertex. This is an integral over the whole plane, not use of
a pre-integrated bulk-to-boundary propagator. -/
open Filter Real Complex MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceParallelVolume
def kernel (n:ℕ) (b:ℝ) (x:ℂ):ℝ:=1/(‖x‖^2+b)^(n+4)
def rad (n:ℕ) (b r:ℝ):=r/(r^2+b)^(n+4)
def anti (n:ℕ) (b r:ℝ):= -1/(r^2+b)^(n+3)
theorem der (n:ℕ) {b:ℝ} (B:0<b) (r:ℝ):
    HasDerivAt (anti n b) (2*(n+3)*rad n b r) r := by
  have D:0<r^2+b:=by positivity
  unfold anti
  convert (hasDerivAt_const (𝕜:=ℝ) r (-1:ℝ)).fun_div
    ((((hasDerivAt_id' r).fun_pow 2).add_const b).fun_pow (n+3)) (pow_ne_zero _ D.ne') using 1
  simp only [rad,Nat.cast_add,Nat.cast_ofNat,show n+3-1=n+2 by omega,
    show (2:ℕ)-1=1 by decide,pow_one,mul_one,zero_mul,sub_neg_eq_add]
  simp only [show n+4=(n+2)+2 by omega,show n+3=(n+2)+1 by omega,pow_add]
  field_simp [D.ne'] <;>ring
theorem integral_rad (n:ℕ) {b:ℝ} (B:0<b):
    (∫r in Ioi (0:ℝ),rad n b r)=1/(2*(n+3)*b^(n+3)) := by
  have T:Tendsto (anti n b) atTop (𝓝 0):=tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (show n+3≠0 by omega))).comp (tendsto_atTop_add_const_right _ b (tendsto_pow_atTop (by decide : (2:ℕ)≠0))))
  have I:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun x _ ↦der n B x)
    (fun x hx ↦by have hx':0≤x:=hx.out.le;unfold rad;positivity) T
  rw [integral_const_mul] at I;simp [anti] at I
  have N:0<(n:ℝ)+3:=by positivity
  apply (eq_div_iff (by positivity : 2*((n:ℝ)+3)*b^(n+3)≠0)).mpr
  field_simp [B.ne'] at I;linear_combination I
theorem parallel (n:ℕ) {b:ℝ} (B:0<b):
    (∫x:ℂ,kernel n b x)=π/((n+3)*b^(n+3)) := by
  rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g:=fun p:ℝ×ℝ ↦rad n b p.1*(1:ℝ)) (by intro p hp;simp [kernel,rad,Complex.norm_polarCoord_symm,abs_of_pos hp.1.out,smul_eq_mul,div_eq_mul_inv])]
  rw [Measure.volume_eq_prod,setIntegral_prod_mul (rad n b) (fun _ ↦(1:ℝ)),integral_rad n B];simp [Real.volume_real_Ioo_of_le (by linarith [pi_pos]: -π≤π)]
  
  field_simp [B.ne'] <;>ring
theorem L1 (n:ℕ) {b:ℝ} (B:0<b):Integrable (kernel n b):=
  Integrable.of_integral_ne_zero ((parallel n B).trans_ne (by positivity))
#print axioms parallel
end AdS5CFT4.Localization.SurfaceParallelVolume



