import AdS5CFT4.SUSY.CrossedDODoubleTracePhase
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Genuine endpoint integral compensating the possible long twist
approaching the unitarity wall. At p>0, the normalized logarithmic
radial mass ∫₀ᶜ(r/c)^p(−log r)dr/r = p⁻²−log(c)/p.
The exact Lorentzian sin²(πp) weight makes this uniformly bounded
even when p→0⁺, rather than requiring a uniform spectral twist gap. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Set Filter MeasureTheory
open scoped Topology

def endpointLogWeight(p c r:ℝ):ℝ:=(r/c)^p*(-Real.log r)/r

def endpointMap(c t:ℝ):ℝ:=c*Real.exp (-t)

lemma actual_endpoint_map_image(c:ℝ)(C:0<c):(endpointMap c) '' Ioi (0:ℝ)=Ioo 0 c:=by
  ext r
  constructor
  · rintro ⟨t,T,rfl⟩
    have T0:0<t:=T
    unfold endpointMap
    exact ⟨mul_pos C (exp_pos _),mul_lt_of_lt_one_right C (exp_lt_one_iff.mpr (neg_neg_of_pos T0))⟩
  · intro R
    have X:0<c/r:=div_pos C R.1
    have N:1<c/r:=(one_lt_div R.1).mpr R.2
    refine ⟨Real.log (c/r),show 0<Real.log (c/r) from Real.log_pos N,?_⟩
    unfold endpointMap
    rw [exp_neg,Real.exp_log X]
    field_simp [C.ne',R.1.ne']

lemma actual_endpoint_map_injective(c:ℝ)(C:0<c):Function.Injective (endpointMap c):=by
  intro x y E
  unfold endpointMap at E
  have J:=Real.exp_injective (mul_left_cancel₀ C.ne' E)
  linarith

lemma actual_endpoint_map_deriv(c t:ℝ):
    HasDerivAt (endpointMap c) (-c*Real.exp (-t)) t:=by
  unfold endpointMap
  convert ((hasDerivAt_id t).neg.exp).const_mul c using 1
  · funext z;simp only [Pi.neg_apply,id_eq]
  · simp only [Pi.neg_apply,id_eq];ring

lemma actual_endpoint_pull(p c t:ℝ)(C:0<c):
    |-c*Real.exp (-t)| • endpointLogWeight p c (endpointMap c t)=
      Real.exp (-(p*t))*(t-Real.log c):=by
  have E:0<Real.exp (-t):=exp_pos _
  have V:c*Real.exp (-t)≠0:=(mul_pos C E).ne'
  unfold endpointLogWeight endpointMap
  rw [show -c*Real.exp (-t)= -(c*Real.exp (-t)) by ring,abs_neg,abs_of_pos (mul_pos C E),smul_eq_mul,
    mul_div_cancel_left₀ _ C.ne',Real.log_mul C.ne' E.ne',Real.log_exp,rpow_def_of_pos E,Real.log_exp,show (-t)*p= -(p*t) by ring]
  field_simp [V]
  ring

lemma actual_endpoint_exp_zero(p:ℝ)(P:0<p):
    IntegrableOn (fun t:ℝ=>Real.exp (-(p*t))) (Ioi (0:ℝ)):=by
  have E:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=0) (b:=p) (by norm_num) zero_lt_one P
  simpa only [rpow_one,rpow_zero,one_mul,neg_mul] using E

lemma actual_endpoint_exp_one(p:ℝ)(P:0<p):
    IntegrableOn (fun t:ℝ=>t*Real.exp (-(p*t))) (Ioi (0:ℝ)):=by
  have E:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=p) (by norm_num) zero_lt_one P
  simpa only [rpow_one,neg_mul] using E

lemma actual_endpoint_exp_mass_zero(p:ℝ)(P:0<p):
    (∫t in Ioi (0:ℝ),Real.exp (-(p*t)))=1/p:=by
  have E:=integral_rpow_mul_exp_neg_mul_Ioi (a:=1) zero_lt_one P
  simpa only [sub_self,rpow_zero,one_mul,rpow_one,Real.Gamma_one,mul_one] using E

lemma actual_endpoint_exp_mass_one(p:ℝ)(P:0<p):
    (∫t in Ioi (0:ℝ),t*Real.exp (-(p*t)))=1/p^2:=by
  have E:=integral_rpow_mul_exp_neg_mul_Ioi (a:=2) two_pos P
  norm_num [Real.rpow_one,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at E
  simpa only [one_div] using E

theorem actual_endpoint_log_integrable(p c:ℝ)(P:0<p)(C:0<c):
    IntegrableOn (endpointLogWeight p c) (Ioo (0:ℝ) c):=by
  have I:IntegrableOn (fun t:ℝ=>Real.exp (-(p*t))*(t-Real.log c)) (Ioi (0:ℝ)):=by
    have J:=(actual_endpoint_exp_one p P).sub ((actual_endpoint_exp_zero p P).const_mul (Real.log c))
    apply J.congr
    filter_upwards with t
    change t*Real.exp (-(p*t))-Real.log c*Real.exp (-(p*t))=_
    ring
  rw [←actual_endpoint_map_image c C,integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun t _=>(actual_endpoint_map_deriv c t).hasDerivWithinAt) (actual_endpoint_map_injective c C).injOn]
  apply I.congr
  filter_upwards with t
  exact (actual_endpoint_pull p c t C).symm

theorem actual_endpoint_log_mass(p c:ℝ)(P:0<p)(C:0<c):
    (∫r in Ioo (0:ℝ) c,endpointLogWeight p c r)=1/p^2-Real.log c/p:=by
  rw [←actual_endpoint_map_image c C,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun t _=>(actual_endpoint_map_deriv c t).hasDerivWithinAt) (actual_endpoint_map_injective c C).injOn,
    setIntegral_congr_fun measurableSet_Ioi (fun t _=>actual_endpoint_pull p c t C)]
  have E:(fun t:ℝ=>Real.exp (-(p*t))*(t-Real.log c))=
      fun t=>t*Real.exp (-(p*t))-Real.log c*Real.exp (-(p*t)):=by funext t;ring
  rw [E,integral_sub (actual_endpoint_exp_one p P) ((actual_endpoint_exp_zero p P).const_mul (Real.log c)),
    integral_const_mul,actual_endpoint_exp_mass_one p P,actual_endpoint_exp_mass_zero p P]
  ring

def endpointPhase(p:ℝ):ℝ:=2*(Real.sin (π*p))^2
def endpointMassBound(c:ℝ):ℝ:=2*π^2+(2*π^2+2)*(-Real.log c)

lemma endpointPhase_nonneg(p:ℝ):0≤endpointPhase p:=by unfold endpointPhase;positivity

theorem actual_endpoint_phase_uniform(p c:ℝ)(P:0<p)(C:c∈Ioo (0:ℝ) 1):
    endpointPhase p*(1/p^2-Real.log c/p)≤endpointMassBound c:=by
  have E:=pow_le_pow_left₀ (abs_nonneg (Real.sin (π*p))) (Real.abs_sin_le_abs (x:=π*p)) 2
  rw [sq_abs,sq_abs,mul_pow] at E
  have A:endpointPhase p≤2*π^2*p^2:=by unfold endpointPhase;nlinarith only [E]
  have B:endpointPhase p≤2:=by unfold endpointPhase;nlinarith [Real.sin_sq_add_cos_sq (π*p),sq_nonneg (Real.cos (π*p))]
  have U:endpointPhase p/p^2≤2*π^2:=(div_le_iff₀ (sq_pos_of_pos P)).mpr A
  have V:endpointPhase p/p≤2*π^2+2:=by
    rcases le_total p 1 with H|H
    · have J:endpointPhase p/p≤2*π^2*p:=(div_le_iff₀ P).mpr (by nlinarith only [A])
      have K:=mul_le_mul_of_nonneg_left H (show 0≤2*π^2 by positivity)
      linarith
    · have J:endpointPhase p/p≤2:=(div_le_iff₀ P).mpr (by linarith [B,H])
      linarith [sq_nonneg π]
  have N:0≤ -Real.log c:=neg_nonneg.mpr (Real.log_nonpos C.1.le C.2.le)
  have J:=mul_le_mul_of_nonneg_left V N
  unfold endpointMassBound
  calc
    _=endpointPhase p/p^2+(-Real.log c)*(endpointPhase p/p):=by ring
    _≤2*π^2+(-Real.log c)*(2*π^2+2):=add_le_add U J
    _=_:=by ring

#print axioms actual_endpoint_log_integrable
#print axioms actual_endpoint_log_mass
#print axioms actual_endpoint_phase_uniform
end AdS5CFT4.SUSY.CrossedDO
