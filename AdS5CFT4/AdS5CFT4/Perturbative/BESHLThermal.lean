import AdS5CFT4.Perturbative.BESDressingStrong
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Smooth thermal factor for the selected Hernández–López
strong dressing coefficient. Rather than differentiating a
singular quotient at zero or assuming a Bernoulli expansion,
use the genuine positive compact moments H_n(t)=∫₀¹ sⁿe^{ts}ds.
The physical Bose factor equals 1/H_0 on t>0; its smooth
extension has actual derivative h'(0)=−1/2, uniformly
bounded on the whole positive ray. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set MeasureTheory Filter Metric
open scoped Interval Topology

def hmom(n:ℕ)(t:ℝ):ℝ:=∫s in (0:ℝ)..1,s^n*exp (t*s)

theorem hmom_jet(n:ℕ)(t:ℝ):HasDerivAt (hmom n) (hmom (n+1) t) t:=by
  let F:ℝ→ℝ→ℝ:=fun u s=>s^n*exp (u*s)
  let D:ℝ→ℝ→ℝ:=fun u s=>s^(n+1)*exp (u*s)
  have FC(u:ℝ):Continuous (F u):=by unfold F;fun_prop
  have DC(u:ℝ):Continuous (D u):=by unfold D;fun_prop
  have E(u s:ℝ):HasDerivAt (fun v=>F v s) (D u s) u:=by
    have H:=(((hasDerivAt_id' u).mul_const s).exp).const_mul (s^n)
    convert H using 1
    unfold D;rw [pow_succ];ring
  have P(s:ℝ)(S:s∈uIcc (0:ℝ) 1)(u:ℝ)(U:u∈ball t 1):‖D u s‖≤exp (|t|+1):=by
    have I:s∈Icc (0:ℝ) 1:=by simpa [uIcc_of_le zero_le_one] using S
    have J:|u-t|<1:=by simpa [mem_ball,Real.dist_eq] using U
    have L:u≤|t|+1:=by linarith [(abs_lt.mp J).2,le_abs_self t]
    have K:u*s≤|t|+1:=by
      by_cases H:0 ≤ u
      · calc _≤u*1:=mul_le_mul_of_nonneg_left I.2 H
             _≤_:=by linarith
      · have :=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H) I.1
        linarith [abs_nonneg t]
    unfold D
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg I.1 _) (exp_nonneg _))]
    calc _≤1*exp (u*s):=mul_le_mul_of_nonneg_right (pow_le_one₀ I.1 I.2) (exp_nonneg _)
         _≤_:=by rw [one_mul];exact exp_le_exp.mpr K
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=1) (μ:=volume) (F:=F) (F':=D) (bound:=fun _=>exp (|t|+1))
    (ball_mem_nhds t zero_lt_one)
    (.of_forall fun u=>(FC u).aestronglyMeasurable) ((FC t).intervalIntegrable _ _)
    (DC t).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · exact ae_of_all _ fun s S u U=>P s (uIoc_subset_uIcc S) u U
  · exact ae_of_all _ fun s _ u _=>E u s

theorem hmom_cont(n:ℕ):Continuous (hmom n):=
  continuous_iff_continuousAt.mpr fun t=>(hmom_jet n t).continuousAt

theorem hmom_zero(t:ℝ):0 < hmom 0 t:=by
  unfold hmom
  have H:Continuous (fun s:ℝ=>s^0*exp (t*s)):=by fun_prop
  exact intervalIntegral.intervalIntegral_pos_of_pos (H.intervalIntegrable _ _)
    (fun s=>by simp only [pow_zero,one_mul];positivity) zero_lt_one

theorem hmom_eval {t:ℝ}(T:t≠0):hmom 0 t=(exp t-1)/t:=by
  unfold hmom
  simp only [pow_zero,one_mul]
  have D(s:ℝ):HasDerivAt (fun y=>exp (t*y)/t) (exp (t*s)) s:=by
    have H:=(((hasDerivAt_id' s).const_mul t).exp).div_const t
    convert H using 1
    field_simp [T]
  have C:Continuous (fun s:ℝ=>exp (t*s)):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>D s) (C.intervalIntegrable _ _)]
  simp [exp_zero,mul_zero,mul_one,sub_div]

def hlThermal(t:ℝ):ℝ:=1/hmom 0 t
def hlJet(t:ℝ):ℝ:= -hmom 1 t/(hmom 0 t)^2

theorem hl_deriv(t:ℝ):HasDerivAt hlThermal (hlJet t) t:=by
  unfold hlThermal hlJet
  rw [show (fun u:ℝ=>1/hmom 0 u)=(hmom 0)⁻¹ by funext u;simp [one_div] ]
  exact (hmom_jet 0 t).inv (hmom_zero t).ne'

theorem hl_eq_bose {t:ℝ}(T:0<t):hlThermal t=boseMoment 1 t:=by
  unfold hlThermal boseMoment
  rw [hmom_eval T.ne',pow_one]
  field_simp [T.ne',(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne']

theorem hl_zero:hlThermal 0=1:=by
  unfold hlThermal hmom
  simp

theorem hmom_one_zero:hmom 1 0=1/2:=by
  unfold hmom
  simp only [mul_zero,zero_mul,exp_zero,mul_one,pow_one]
  rw [integral_id]
  ring

theorem hl_jet_zero:hlJet 0= -(1/2):=by
  unfold hlJet
  rw [hmom_one_zero]
  have Z:hmom 0 0=1:=by unfold hmom;simp
  rw [Z];ring

theorem hl_jet_cont:Continuous hlJet:=by
  unfold hlJet
  exact (hmom_cont 1).neg.div ((hmom_cont 0).pow 2)
    (fun t=>pow_ne_zero 2 (hmom_zero t).ne')

theorem hmom_zero_lower {t:ℝ}(T:0 ≤ t):1≤hmom 0 t:=by
  unfold hmom
  have C:Continuous (fun s:ℝ=>s^0*exp (t*s)):=by fun_prop
  have H:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one
    (intervalIntegrable_const (c:=(1:ℝ))) (C.intervalIntegrable _ _)
    (fun s (S:s∈Icc (0:ℝ) 1)=>by
      simp only [pow_zero,one_mul]
      exact one_le_exp_iff.mpr (mul_nonneg T S.1))
  simpa using H

theorem hmom_one_bounds(t:ℝ):0 ≤ hmom 1 t ∧ hmom 1 t≤hmom 0 t:=by
  have C (n:ℕ):Continuous (fun s:ℝ=>s^n*exp (t*s)):=by fun_prop
  unfold hmom
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun s S=>mul_nonneg (pow_nonneg S.1 _) (exp_nonneg _))
  · apply intervalIntegral.integral_mono_on zero_le_one ((C 1).intervalIntegrable _ _) ((C 0).intervalIntegrable _ _)
    intro s S
    simp only [pow_one,pow_zero,one_mul]
    exact mul_le_of_le_one_left (exp_nonneg _) S.2

theorem hl_jet_bound {t:ℝ}(T:0 ≤ t):‖hlJet t‖≤1:=by
  have P:=hmom_zero t
  have L:=hmom_zero_lower T
  have H:=hmom_one_bounds t
  unfold hlJet
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg H.1,abs_of_nonneg (sq_nonneg _)]
  apply (div_le_one (sq_pos_of_pos P)).2
  exact H.2.trans (by nlinarith)

#print axioms hl_deriv
#print axioms hl_eq_bose
#print axioms hl_jet_zero
#print axioms hl_jet_bound
end AdS5CFT4.Perturbative.BES
