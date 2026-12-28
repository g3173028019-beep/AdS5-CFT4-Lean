import AdS5CFT4.Perturbative.MHVCubeFTC
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Actual massive triangle period, not a named divergent subtraction

The one-dimensional radial positive-mass pinch is a real log ratio in the
coordinate w=4 sinh²q; integrating the true flux yields 4 arsinh²(√v/2).
The clamped global extension is identical to the original parameter
integrand on the entire physical box and is only used for Fubini. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box.Triangle
open Real Set MeasureTheory Function
open scoped Interval
set_option linter.unusedSimpArgs false

def it (v r : ℝ) :=1/(1+max 0 v*J (clip r))
def sh (v : ℝ) :=∫r in (0:ℝ)..1,it v r
def period (v : ℝ) :=∫w in (0:ℝ)..v,sh w
def w (q : ℝ) :=4*sinh q^2
def rho (v : ℝ) :=arsinh (sqrt v/2)
theorem phys {v r : ℝ} (V : 0≤v) (R : r∈uIcc 0 1) : it v r=1/(1+v*J r):=by rw [it,max_eq_right V,clip_eq R]
theorem it_cont : Continuous (Function.uncurry it):=by
  have R : Continuous (fun p : ℝ×ℝ=>clip p.2):=cclip.comp continuous_snd
  have N (p : ℝ×ℝ) : 1+max 0 p.1*J (clip p.2)≠0:=by
    have H:=clip_in p.2;unfold J;have a:=H.1;have b:=sub_nonneg.mpr H.2;positivity
  apply continuous_const.div _ N;unfold J;fun_prop
theorem shape_cont : Continuous sh:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=it) it_cont 0 1

def left (q r : ℝ) :=cosh q+sinh q*(2*r-1)
def right (q r : ℝ) :=cosh q-sinh q*(2*r-1)
def prim (q r : ℝ) :=(log (left q r)-log (right q r))/(4*sinh q*cosh q)
theorem positive {q r : ℝ} (Q : 0<q) (R : r∈uIcc 0 1) : 0<left q r ∧ 0<right q r:=by
  rw [uIcc_of_le (by norm_num)] at R;have A:=R.1;have B:=R.2;have H:=sinh_pos_iff.mpr Q
  have E:=Real.cosh_sub_sinh q;have P:=exp_pos (-q)
  unfold left right;constructor <;>nlinarith [mul_nonneg H.le A,mul_nonneg H.le (sub_nonneg.mpr B)]
theorem factor (q r : ℝ) : left q r*right q r=1+w q*J r:=by
  unfold left right w J;linear_combination Real.cosh_sq_sub_sinh_sq q

theorem primary {q : ℝ} (Q : 0<q) {r : ℝ} (R : r∈uIcc 0 1) :
    HasDerivAt (prim q) (it (w q) r) r:=by
  obtain ⟨L,M⟩:=positive Q R
  have D:=(((hasDerivAt_id r).const_mul 2).sub_const 1).const_mul (sinh q)
  have A : HasDerivAt (left q) (sinh q*(2*1)) r:=(D.const_add _)
  have B : HasDerivAt (right q) (-(sinh q*(2*1))) r:=(D.const_sub _)
  apply (((A.log L.ne').sub (B.log M.ne')).div_const _).congr_deriv
  rw [phys (by unfold w;positivity) R,←factor]
  field_simp [L.ne',M.ne',(sinh_pos_iff.mpr Q).ne',(cosh_pos q).ne'];unfold left right;ring

theorem shape_arc {q : ℝ} (Q : 0<q) : sh (w q)=q/(sinh q*cosh q):=by
  have P : Continuous (fun r : ℝ=>(w q,r)):=continuous_const.prodMk continuous_id
  have C:=it_cont.comp P
  change Continuous (fun r : ℝ=>it (w q) r) at C
  unfold sh;rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r R=>primary Q R) (C.intervalIntegrable 0 1)]
  have A: left q 1=exp q:=by unfold left;rw [show 2*(1:ℝ)-1=1 by norm_num,mul_one,Real.cosh_add_sinh]
  have B: left q 0=exp (-q):=by simp [left,←sub_eq_add_neg,Real.cosh_sub_sinh]
  have E: right q 1=exp (-q):=by unfold right;rw [show 2*(1:ℝ)-1=1 by norm_num,mul_one,Real.cosh_sub_sinh]
  have F: right q 0=exp q:=by simp [right,Real.cosh_add_sinh]
  rw [prim,prim,A,B,E,F,log_exp,log_exp];ring

theorem w_deriv (q : ℝ) : HasDerivAt w (8*sinh q*cosh q) q:=by
  apply (((hasDerivAt_sinh q).pow 2).const_mul 4).congr_deriv;ring
theorem period_arc {q : ℝ} (Q : 0≤q) : period (w q)=4*q^2:=by
  have I:=intervalIntegral.integral_comp_mul_deriv (g:=sh) (fun x (_ : x∈uIcc (0:ℝ) q)=>w_deriv x) (by fun_prop) shape_cont
  have Z : w 0=0:=by simp [w]
  rw [Z] at I;rw [period,←I]
  rw [intervalIntegral.integral_congr (g:=fun x : ℝ=>8*x) ?_,intervalIntegral.integral_const_mul,integral_id];ring
  intro x X;rw [uIcc_of_le Q] at X;rcases eq_or_lt_of_le X.1 with x0|x0
  · simp [←x0]
  · dsimp only [Function.comp_apply];rw [shape_arc x0];field_simp [sinh_pos_iff.mpr x0|>.ne',(cosh_pos x).ne'] <;>ring

theorem parameter_value {v : ℝ} (V : 0≤v) : period v=4*rho v^2:=by
  have R : 0≤rho v:=by unfold rho;rw [Real.arsinh_nonneg_iff];positivity
  have W : w (rho v)=v:=by unfold w rho;rw [sinh_arsinh];rw [div_pow,sq_sqrt V];ring
  have H:=period_arc R;rw [W] at H;exact H

end AdS5CFT4.Perturbative.FourCusp.Box.Triangle
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.Triangle.parameter_value
