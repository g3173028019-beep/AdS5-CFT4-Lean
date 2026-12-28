import AdS5CFT4.SUSY.MarginalSpinScalarMatch
/-! At the long-current wall g=(Δ−ℓ−2)/2→0⁺, the lower
Gauss coefficient has a simple pole. Multiply by its actual
gap 2g and shift the series by one. Exact algebra reveals
the regular would-be-null lower seed with h=1. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter MarginalDescendant
open scoped Topology

def lowResidue(g s:ℝ)(n:ℕ):ℝ:=
 (g+s)^2*rise (g+s+1) n^2/(rise (2*g+1) n*((n+1).factorial:ℝ))
lemma rise_head(a:ℝ)(n:ℕ):rise a (n+1)=a*rise (a+1) n:=by
 rw [rise_succ,rise_shift_product]
lemma rise_one(n:ℕ):rise 1 n=(n.factorial:ℝ):=by
 induction n with
 | zero=>simp [rise]
 | succ n ih=>rw [rise_succ,ih,Nat.factorial_succ];push_cast;ring
lemma rise_two(n:ℕ):rise 2 n=((n+1).factorial:ℝ):=by
 have H:=rise_head 1 n
 rw [rise_one,one_mul] at H
 rw [show (1:ℝ)+1=2 by norm_num] at H;exact H.symm

theorem actual_lowResidue_coeff{g:ℝ}(hg:0<g)(s:ℝ)(n:ℕ):
 2*g*coeff g s (n+1)=lowResidue g s n:=by
 unfold coeff lowResidue
 rw [rise_head (g+s) n,rise_head (2*g) n]
 field_simp [(show 2*g≠0 by positivity)] <;>ring
theorem lowResidue_zero(s:ℝ)(n:ℕ):lowResidue 0 s n=s^2*coeff 1 s n:=by
 unfold lowResidue coeff
 norm_num only [zero_add, mul_zero,one_mul]
 rw [rise_one,rise_two]
 ring

lemma rise_cont(n:ℕ):Continuous (fun a:ℝ=>rise a n):=by
 induction n with
 | zero=>simp [rise,continuous_const]
 | succ n ih=>
   simp_rw [rise_succ]
   exact ih.mul (continuous_id.add continuous_const)
lemma lowResidue_contAt_zero(s:ℝ)(n:ℕ):ContinuousAt (fun g=>lowResidue g s n) 0:=by
 have R:Continuous (fun g:ℝ=>rise (g+s+1) n):=(rise_cont n).comp (by fun_prop)
 have T:Continuous (fun g:ℝ=>rise (2*g+1) n):=(rise_cont n).comp (by fun_prop)
 unfold lowResidue
 exact ((by fun_prop:Continuous (fun g:ℝ=>(g+s)^2)).mul (R.pow 2)).continuousAt.div
    (T.mul continuous_const).continuousAt
    (by simpa using (mul_ne_zero (rise_pos zero_lt_one n).ne'
       (show ((n+1).factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero (n+1))))
lemma mixedCoeff_contAt{h:ℝ}(hh:0<h)(s:ℝ)(n:ℕ):ContinuousAt (fun t=>coeff t s n) h:=by
 have R:Continuous (fun t:ℝ=>rise (t+s) n):=(rise_cont n).comp (continuous_id.add continuous_const)
 have T:Continuous (fun t:ℝ=>rise (2*t) n):=(rise_cont n).comp (continuous_const.mul continuous_id)
 unfold coeff
 exact (R.pow 2).continuousAt.div (T.mul continuous_const).continuousAt
    (mul_ne_zero (rise_pos (by positivity) n).ne' (by exact_mod_cast Nat.factorial_ne_zero n))
theorem actual_lowResidue_limit(s:ℝ)(n:ℕ):
 Tendsto (fun g:ℝ=>lowResidue g s n) (𝓝[>] 0) (𝓝 (s^2*coeff 1 s n)):=by
 rw [←lowResidue_zero]
 exact (lowResidue_contAt_zero s n).tendsto.mono_left nhdsWithin_le_nhds
#print axioms actual_lowResidue_coeff
#print axioms actual_lowResidue_limit
end AdS5CFT4.SUSY.MarginalSpin
