import AdS5CFT4.Gauge.MagneticWaveSeed
import AdS5CFT4.Gauge.MagneticWaveOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Actual small-frequency magnetic shear waves
The geometric coefficients are continuous on the entire compactified
exterior. Banach's theorem supplies the horizon-normalized wave derivative;
neither matching functions nor an analytic susceptibility is an input. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open ShearVolterra MeasureTheory Real Set Filter
open scoped Topology Interval NNReal
def cx (a:CReal):ShearVolterra.Space:=⟨fun x=>(a x:ℂ),Complex.continuous_ofReal.comp a.continuous⟩
def cinv (a:CReal) (h:∀x,0<a x):ShearVolterra.Space:=⟨fun x=>(a x:ℂ)⁻¹,
  (Complex.continuous_ofReal.comp a.continuous).inv₀ (fun x=>Complex.ofReal_ne_zero.mpr (h x).ne')⟩
def A (C:Coeff):=‖cinv C.L C.lp‖*(1+3*‖cinv C.M C.mp‖*‖cx C.M‖)
def D (C:Coeff):=‖cinv C.L C.lp*cx C.S‖
def Near (C:Coeff) (s:ℂ):Prop:=‖s‖*A C<1/2
instance (C:Coeff) (s:ℂ):Decidable (Near C s):=inferInstanceAs (Decidable (_<_))
theorem eventually_near (C:Coeff):∀ᶠ s in 𝓝 (0:ℂ),Near C s:=by
  have h:Tendsto (fun s:ℂ=>‖s‖*A C) (𝓝 0) (𝓝 0):=by simpa using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.mul_const (A C)
  exact h.eventually_lt_const (by norm_num)
def act (C:Coeff) (s:ℂ) (X:ShearVolterra.Space):ShearVolterra.Space:=s • (cinv C.L C.lp*(cx C.S-kernel (cx C.M) (cinv C.M C.mp) X))
private theorem act_bound (C:Coeff) (s:ℂ) (X Y:ShearVolterra.Space):‖act C s X-act C s Y‖≤(‖s‖*A C)*‖X-Y‖:=by
  have e:act C s X-act C s Y=s • (-(cinv C.L C.lp*kernel (cx C.M) (cinv C.M C.mp) (X-Y))):=by
    apply ContinuousMap.ext;intro x
    simp only [act,kernel_sub,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.neg_apply,smul_eq_mul];ring
  rw [e,norm_smul,norm_neg]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le (cinv C.L C.lp) (kernel (cx C.M) (cinv C.M C.mp) (X-Y))) (norm_nonneg s)).trans
  calc
    _≤‖s‖*(‖cinv C.L C.lp‖*((1+3*‖cinv C.M C.mp‖*‖cx C.M‖)*‖X-Y‖)):=by gcongr;exact kernel_bound (cx C.M) (cinv C.M C.mp) (X-Y)
    _=_:=by unfold A;ring
theorem contracts {C:Coeff} {s:ℂ} (h:Near C s):ContractingWith (1/2:ℝ≥0) (act C s):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y;rw [dist_eq_norm,dist_eq_norm];exact (act_bound ..).trans (mul_le_mul_of_nonneg_right (by norm_num;exact h.le) (norm_nonneg _))
def solution (C:Coeff) (s:ℂ):ShearVolterra.Space:=if h:Near C s then (contracts h).fixedPoint else 0
theorem fixed {C:Coeff} {s:ℂ} (h:Near C s):act C s (solution C s)=solution C s:=by
  rw [solution,dif_pos h];exact (contracts h).fixedPoint_isFixedPt
theorem unique {C:Coeff} {s:ℂ} (h:Near C s) {X:ShearVolterra.Space} (eq:act C s X=X):X=solution C s:=by
  rw [solution,dif_pos h];exact (contracts h).fixedPoint_unique eq
theorem control (C:Coeff) (s:ℂ):‖solution C s‖≤2*‖s‖*D C:=by
  by_cases h:Near C s
  · have e:=(contracts h).dist_fixedPoint_le (0:ShearVolterra.Space)
    rw [solution,dif_pos h]
    have z:‖act C s 0‖=‖s‖*D C:=by simp only [act,kernel_zero,sub_zero,norm_smul,D]
    simpa [dist_eq_norm] using e.trans (show dist (0:ShearVolterra.Space) (act C s 0)/(1-((1/2:ℝ≥0):ℝ))≤2*‖s‖*D C by norm_num [dist_eq_norm,z];linarith)
  · rw [solution,dif_neg h,norm_zero];unfold D;positivity
def wf (C:Coeff) (s:ℂ) (x:ℝ):=solution C s (clip x)
def mode (C:Coeff) (s:ℂ) (x:ℝ):=1-∫t in x..1,wf C s t
theorem wfCont (C:Coeff) (s:ℂ):Continuous (wf C s):=(solution C s).continuous.comp clipC
theorem modeD (C:Coeff) (s:ℂ) (x:ℝ):HasDerivAt (mode C s) (wf C s x) x:=by
  have h:=intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1) ((wfCont C s).intervalIntegrable ..)
    ((wfCont C s).stronglyMeasurableAtFilter ..) (wfCont C s).continuousAt
  apply ((hasDerivAt_const x (1:ℂ)).fun_sub h).congr_deriv;simp
theorem mode_hor (C:Coeff) (s:ℂ):mode C s 1=1:=by simp [mode]
theorem mode_uv (C:Coeff):Tendsto (fun s:ℂ=>mode C s 0) (𝓝 0) (𝓝 1):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr;apply squeeze_zero (fun _=>norm_nonneg _)
    (fun s=>show ‖mode C s 0-1‖≤2*‖s‖*D C by
      rw [mode,sub_sub_cancel_left,norm_neg]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (f:=wf C s)
        (fun t _=>((solution C s).norm_coe_le_norm (clip t)).trans (control C s)))
  simpa using ((continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.const_mul 2).mul_const (D C)
#print axioms unique
#print axioms mode_uv
end AdS5CFT4.Gauge.MagneticShear.Compact
