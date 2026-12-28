import AdS5CFT4.Gauge.ShearSpectralInverse
import AdS5CFT4.Gauge.BulkSoundGreen
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-! # Real-frequency ingoing shear: exact horizon band and potential
The positive tortoise x=T(s) increases toward the future horizon.
Writing the canonical wave as ψ=s^{-3/2}φ converts the tensor equation
to ψ''+(ω²−V)ψ=0 with V=3(1−s⁴)(5+3s⁴)/(4s²).
This file constructs the actual short horizon band s=a+(1−a)t; the
factor V dx becomes a bounded smooth density in t, even though the
oscillating phase does not have a limit at t=1.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
structure Band where
  a:ℝ
  alo:1/2 ≤ a
  ahi:a<1
def width (B:Band):ℝ:=1-B.a
theorem width_pos (B:Band):0<width B:=sub_pos.mpr B.ahi
def narrow (ω:ℝ) (h:0<ω):Band:=⟨1-min (1/4) (ω/100),by linarith [min_le_left (1/4:ℝ) (ω/100)],
  sub_lt_self 1 (lt_min (by norm_num) (by positivity))⟩
theorem narrow_bound {ω:ℝ} (h:0<ω):width (narrow ω h)≤ω/100:=by
  unfold width narrow;dsimp;linarith [min_le_right (1/4:ℝ) (ω/100)]
def rad (B:Band) (t:ℝ):ℝ:=B.a+width B*(clip t:ℝ)
theorem rad_mem (B:Band) (t:ℝ):rad B t∈Icc (1/2:ℝ) 1:=by
  unfold rad;constructor
  · linarith [B.alo,mul_nonneg (width_pos B).le (clip t).property.1]
  · linarith [mul_le_mul_of_nonneg_left (clip t).property.2 (width_pos B).le,show B.a+width B=1 by unfold width;ring]
theorem rad_interior (B:Band) {t:ℝ} (h:t<1):rad B t∈Ioo (0:ℝ) 1:=by
  have p:0<(rad B t):=lt_of_lt_of_le (by norm_num) (rad_mem B t).1
  have l:(clip t:ℝ)<1:=by
    by_cases z:0≤t
    · have q:=congrArg Subtype.val (projIcc_of_mem zero_le_one (show t∈Icc (0:ℝ) 1 from ⟨z,h.le⟩));exact q.trans_lt h
    · change max 0 (min 1 t)<1
      rw [max_eq_left (by linarith [min_le_right (1:ℝ) t])];norm_num
  refine ⟨p,?_⟩
  unfold rad;have e:=mul_lt_mul_of_pos_left l (width_pos B)
  unfold width at *;linarith
theorem rad_cont (B:Band):Continuous (rad B):=continuous_const.add (continuous_const.mul (continuous_subtype_val.comp clipC))
theorem rad_deriv (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):HasDerivAt (rad B) (width B) t:=by
  have d:HasDerivAt (fun x:ℝ=>B.a+width B*x) (width B) t:=by simpa using ((hasDerivAt_id' t).const_mul (width B)).const_add B.a
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx
  have e:(clip x:ℝ)=x:=congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx))
  unfold rad;rw [e]
def pot (s:ℝ):ℝ:=3*black s*(5+3*s^4)/(4*s^2)
def dens (B:Band) (t:ℝ):ℝ:=width B*(3*(5+3*(rad B t)^4)/(4*(rad B t)^2))
theorem density (B:Band) (t:ℝ):0≤dens B t ∧ dens B t≤24*width B:=by
  have h:=rad_mem B t
  have p:0<rad B t:=lt_of_lt_of_le (by norm_num) h.1
  have r2:1/4≤(rad B t)^2:=by norm_num at *;nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (show 0≤rad B t+1/2 by positivity)]
  have r4:(rad B t)^4≤1:=by simpa using pow_le_pow_left₀ p.le h.2 4
  unfold dens;constructor
  · exact mul_nonneg (width_pos B).le (div_nonneg (by positivity) (by positivity))
  · rw [mul_comm 24 (width B)]
    apply mul_le_mul_of_nonneg_left _ (width_pos B).le
    apply (div_le_iff₀ (by positivity)).mpr;linarith
theorem density_cont (B:Band):Continuous (dens B):=by
  have p:=rad_cont B
  have n:Continuous (fun t=>3*(5+3*(rad B t)^4)):=continuous_const.mul (continuous_const.add (continuous_const.mul (p.pow 4)))
  have q:Continuous (fun t=>4*(rad B t)^2):=continuous_const.mul (p.pow 2)
  have nn(t:ℝ):4*(rad B t)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')
  exact continuous_const.mul (n.div q nn)
theorem density_optical (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    dens B t=pot (rad B t)*(width B/black (rad B t)):=by
  have p:=rad_interior B h.2
  unfold dens pot;field_simp [p.1.ne',(bpos ⟨p.1.le,p.2⟩).ne'] <;>ring
def phase (ω:ℝ) (B:Band) (t:ℝ):ℂ:=Complex.exp (((ω*T (rad B t):ℝ):ℂ)*I)
theorem phase_norm (ω:ℝ) (B:Band) (t:ℝ):‖phase ω B t‖=1:=by
  unfold phase;rw [Complex.norm_exp];simp
theorem phase_mul (ω ν:ℝ) (B:Band) (t:ℝ):phase ω B t*phase ν B t=phase (ω+ν) B t:=by
  unfold phase;rw [←Complex.exp_add];congr 1;push_cast;ring
theorem phase_zero (B:Band) (t:ℝ):phase 0 B t=1:=by simp [phase]
theorem phase_measurable (ω:ℝ) (B:Band):Measurable (phase ω B):=by
  have M:= (rad_cont B).measurable
  have Tm:Measurable T:=by unfold T;fun_prop
  unfold phase
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul (Tm.comp M))).mul measurable_const)
theorem phase_d (ω:ℝ) (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    HasDerivAt (phase ω B) (((ω*(width B/black (rad B t)):ℝ):ℂ)*I*phase ω B t) t:=by
  have p:=rad_interior B h.2
  have D:=((dT ⟨by linarith [p.1],p.2⟩).comp t (rad_deriv B h)).const_mul ω
  apply ((D.ofReal_comp.mul_const I).cexp).congr_deriv
  unfold phase;simp only [Function.comp_apply];push_cast;ring
#print axioms narrow_bound
#print axioms density_optical
#print axioms phase_d
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

