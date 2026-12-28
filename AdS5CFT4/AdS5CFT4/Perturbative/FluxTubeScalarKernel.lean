import AdS5CFT4.Perturbative.BESBoseMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Basso–Sever–Vieira arXiv:1306.2058 Eq.(6), selected actual
s=1/2 scalar insertion on the Π-shaped Wilson light ray. Physical
input is the one-loop displacement Hamiltonian, with both nearest
neighbors at infinity in the one-particle sector and g²=λ/(16π²).
Prove its literal plane waves are eigenfunctions, with genuine
absolute integrability at t=0 and both infinite ends. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Set Filter
open scoped Interval

def wave(p σ:ℝ):ℂ:=Complex.exp (Complex.I*((p*σ:ℝ):ℂ))
def kernel(p t:ℝ):ℂ:=((exp (-|t|):ℂ)-wave p t)/(sinh |t|:ℂ)
def H(g:ℝ)(ψ:ℝ→ℂ)(σ:ℝ):ℂ:=
    (2*(g:ℂ)^2)*∫t:ℝ,((exp (-|t|):ℂ)*ψ σ-ψ (σ+t))/(sinh |t|:ℂ)
def foldDensity(p t:ℝ):ℝ:=2*(exp (-t)-cos (p*t))/sinh t
def gamma(g p:ℝ):ℝ:=2*g^2*∫t in Ioi (0:ℝ),foldDensity p t

theorem wave_add(p σ t:ℝ):wave p (σ+t)=wave p σ*wave p t:=by
  unfold wave
  rw [←Complex.exp_add]
  congr 1;push_cast;ring

theorem wave_reflect(p t:ℝ):wave p (-t)=wave (-p) t:=by
  unfold wave
  congr 1;push_cast;ring

theorem wave_near(p t:ℝ):‖wave p t-1‖≤|p*t|:=by
  unfold wave
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=p*t))

theorem exp_near {t:ℝ}(T:0≤t):‖(exp (-t):ℂ)-1‖≤t:=by
  have A:exp (-t)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr T)
  have B:1-t≤exp (-t):=by linarith [add_one_le_exp (-t)]
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr A)]
  linarith

theorem kernel_meas(p:ℝ):Measurable (kernel p):=by
  unfold kernel wave;fun_prop

theorem kernel_bound(p:ℝ){t:ℝ}(T:0<t):
    ‖kernel p t‖≤(2*(1+|p|))*BES.boseMoment 1 t:=by
  have A:‖(exp (-t):ℂ)-wave p t‖≤(1+|p|)*t:=by
    calc
      _≤‖(exp (-t):ℂ)-1‖+‖(1:ℂ)-wave p t‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤t+|p*t|:=add_le_add (exp_near T.le) (by rw [norm_sub_rev];exact wave_near p t)
      _=_:=by rw [abs_mul,abs_of_pos T];ring
  have S:0<sinh t:=sinh_pos_iff.mpr T
  have P:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have L:(exp t-1)/2≤sinh t:=by
    rw [sinh_eq]
    have E:exp (-t)≤1:=exp_le_one_iff.mpr (by linarith)
    linarith
  rw [kernel,abs_of_pos T,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S]
  calc
    _≤((1+|p|)*t)/sinh t:=div_le_div_of_nonneg_right A S.le
    _≤((1+|p|)*t)/((exp t-1)/2):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) L
    _=_:=by unfold BES.boseMoment;rw [pow_one];field_simp <;>ring

theorem kernel_positive(p:ℝ):IntegrableOn (kernel p) (Ioi (0:ℝ)):=by
  apply ((BES.bose_L1 1 (by decide)).const_mul (2*(1+|p|))).mono' (kernel_meas p).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact kernel_bound p T

theorem kernel_reflect(p t:ℝ):kernel p (-t)=kernel (-p) t:=by
  simp [kernel,abs_neg,wave_reflect]

theorem kernel_L1(p:ℝ):Integrable (kernel p):=by
  have A:IntegrableOn (kernel p) (Iio (0:ℝ)):=by
    have E:IntegrableOn (fun t:ℝ=>kernel (-p) (-t)) (Iio (-(0:ℝ))) :=
      IntegrableOn.comp_neg_Iio (kernel_positive (-p))
    have F:(fun t:ℝ=>kernel (-p) (-t))=kernel p:=by
      funext t;rw [kernel_reflect,neg_neg]
    simpa only [neg_zero,F] using E
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨Iff.mpr integrableOn_Iic_iff_integrableOn_Iio A,kernel_positive p⟩

theorem kernel_pair(p:ℝ){t:ℝ}(T:0<t):
    kernel p t+kernel p (-t)=(foldDensity p t:ℂ):=by
  rw [kernel_reflect]
  have E:wave p t+wave (-p) t=(2*cos (p*t):ℝ):=by
    unfold wave
    rw [mul_comm Complex.I,Complex.exp_mul_I,mul_comm Complex.I,Complex.exp_mul_I,
      ←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
    rw [show -p*t=-(p*t) by ring,cos_neg,sin_neg]
    push_cast;ring
  unfold kernel
  rw [abs_of_pos T]
  change ((exp (-t):ℂ)-wave p t)/(sinh t:ℂ)+
    ((exp (-t):ℂ)-wave (-p) t)/(sinh t:ℂ)=_
  rw [←add_div,show (exp (-t):ℂ)-wave p t+((exp (-t):ℂ)-wave (-p) t)=
      2*(exp (-t):ℂ)-(wave p t+wave (-p) t) by ring,E]
  unfold foldDensity
  push_cast;ring

theorem fold_L1(p:ℝ):IntegrableOn (foldDensity p) (Ioi (0:ℝ)):=by
  have A:= (kernel_positive p).add (kernel_positive (-p))
  have E:(fun t:ℝ=>kernel p t+kernel (-p) t)=ᵐ[volume.restrict (Ioi 0)]
      fun t=> (foldDensity p t:ℂ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [←kernel_reflect p t,kernel_pair p T]
  have B:=A.congr E
  exact B.re

theorem folded_integral(p:ℝ):(∫t:ℝ,kernel p t)=
    ((∫t in Ioi (0:ℝ),foldDensity p t):ℂ):=by
  have A:IntegrableOn (fun t=>kernel p (-t)) (Ioi (0:ℝ)):=by
    simp_rw [kernel_reflect];exact kernel_positive (-p)
  have E:(∫t in Iic (0:ℝ),kernel p t)=∫t in Ioi (0:ℝ),kernel p (-t):=by
    simpa using (integral_comp_neg_Ioi 0 (kernel p)).symm
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) (kernel_L1 p).integrableOn (kernel_positive p),E,
    add_comm,←integral_add (kernel_positive p) A]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t T=>kernel_pair p T)]

theorem actual_plane_wave(g p σ:ℝ):
    H g (wave p) σ=(gamma g p:ℂ)*wave p σ:=by
  unfold H gamma
  have E:(fun t:ℝ=>((exp (-|t|):ℂ)*wave p σ-wave p (σ+t))/(sinh |t|:ℂ))=
      fun t=>wave p σ*kernel p t:=by
    funext t
    rw [wave_add,kernel]
    ring
  rw [E,integral_const_mul,folded_integral]
  push_cast
  rw [integral_complex_ofReal]
  ring

#print axioms kernel_L1
#print axioms actual_plane_wave
end AdS5CFT4.Perturbative.FluxTube
