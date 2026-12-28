import AdS5CFT4.Gauge.RNVectorCompact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Uniform holographic UV control at finite density
These bounds are for the *constructed* complex-frequency solution throughout
a small disk, sufficient for renormalization. Although Z grows logarithmically,
its instantaneous bound is 1−log x. The UV subtraction below is forced by
the boundary Maxwell source, not by holding a finite cutoff fixed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory
open BulkSound (extn ext_cont ext_val)
open ShearVolterra (Seg)
open scoped Topology
theorem u_range (p:Params) {x:ℝ} (hx:x∈Icc 0 1):0<U p x ∧ U p x≤1:=
  ⟨(exterior p hx).1,by unfold U;linarith [mul_nonneg (beta_range p).1 (sq_nonneg x)]⟩
theorem slope_UV (p:Params) {l:ℂ} (hg:good p l):
    extn (slope p l) 0=l*Y p l 0:=by
  let x:=VectorShear.zero
  let w:=slope p l
  have f:=congrArg (fun T:BulkSound.S=>T x) (fixed p hg)
  have zero:RadialRatio.op 1 (wtS p l) x=0:=by
    change (∫t in (0:ℝ)..1,RadialRatio.kernel 1 _ x t)=_
    simp [RadialRatio.kernel,x,VectorShear.zero]
  have r:BulkSound.rightOp 0 w x=∫t in (0:ℝ)..1,extn w t:=by simpa [x,VectorShear.zero] using BulkSound.right_integral 0 w x
  change w x=l*(_ :ℂ)+l*(-((B p x:ℂ)⁻¹*(BulkSound.rightOp 0 w x+(U p x:ℂ)⁻¹^2*RadialRatio.op 1 (wtS p l) x))) at f
  change extn w (x:ℝ)=l*Y p l x;rw [ext_val]
  rw [f,r,zero];change l*((B p x:ℂ)⁻¹*(U p x:ℂ)⁻¹^2*(numerator p x:ℂ))+_=_
  simp [Y,x,VectorShear.zero,U,B,numerator,w];ring
set_option maxHeartbeats 700000 in
theorem wt_bound (p:Params) (l:ℂ) (x:ℝ) (hx:x∈Icc 0 1) (s:‖slope p l‖≤1):
    ‖extn (wtS p l) x‖≤1:=by
  let v:Seg:=⟨x,hx⟩
  change ‖extn (wtS p l) (v:ℝ)‖≤_;rw [ext_val]
  simp only [wtS,ContinuousMap.mul_apply,ContinuousMap.pow_apply] 
  change ‖(U p x:ℂ)^2*slope p l v‖≤(1:ℝ)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (u_range p hx).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (u_range p hx).1.le (u_range p hx).2)).trans (((slope p l).norm_coe_le_norm v).trans s)
theorem Y_bound (p:Params) (l:ℂ) {x:ℝ} (hx:x∈Icc 0 1) (s:‖slope p l‖≤1):
    ‖Y p l x‖≤2 ∧ ‖Y p l x-Y p l 0‖≤x:=by
  have B (t:ℝ):‖extn (slope p l) t‖≤1:=((slope p l).norm_coe_le_norm _).trans s
  have b (a b:ℝ) (le:a≤b):‖∫t in a..b,extn (slope p l) t‖≤b-a:=by
    simpa [abs_of_nonneg (sub_nonneg.mpr le)] using intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (fun t _=>B t)
  constructor
  · exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [b x 1 hx.2,hx.1])
  · have c:=ext_cont (slope p l)
    have y:Y p l x-Y p l 0=∫t in (0:ℝ)..x,extn (slope p l) t:=by unfold Y;rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 x) (c.intervalIntegrable x 1)];ring
    rw [y];simpa using b 0 x hx.1

theorem Z_bound (p:Params) (l:ℂ) {x:ℝ} (px:0<x) (x1:x≤1) (s:‖slope p l‖≤1):
    ‖Z p l x‖≤1-Real.log x:=by
  have gB (t:ℝ) (t0:t∈Ioc x 1):‖g p l t‖≤t⁻¹:=by
    have pt:=px.trans t0.1
    unfold g;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt]
    simpa [one_div] using div_le_div_of_nonneg_right (wt_bound p l t ⟨pt.le,t0.2⟩ s) pt.le
  have inv:IntervalIntegrable (fun t:ℝ=>t⁻¹) volume x 1:=by
    apply ContinuousOn.intervalIntegrable;exact continuousOn_inv₀.mono (by intro t ht;rw [uIcc_of_le x1] at ht;exact (px.trans_le ht.1).ne')
  have e:=intervalIntegral.norm_integral_le_of_norm_le x1 (.of_forall gB) inv
  rw [integral_inv_of_pos px zero_lt_one,one_div,Real.log_inv] at e
  unfold Z;apply (norm_add_le _ _).trans
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (u_range p (x:=1) ⟨by norm_num,le_rfl⟩).1]
  linarith [pow_le_one₀ (u_range p (x:=1) ⟨by norm_num,le_rfl⟩).1.le (u_range p (x:=1) ⟨by norm_num,le_rfl⟩).2 (n:=2)]
#print axioms slope_UV
#print axioms Z_bound
end AdS5CFT4.Gauge.RNVector.Hot
