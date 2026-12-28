import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Actual positive thermal moments for the dressing kernel.
Same generic exponential-mode/Gamma argument as the independent gas
calculation, extended here to any positive integer power. Odd zeta
values are genuine convergent sums, not assigned constants. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
def zTerm (s n:ℕ):ℝ:=1/((n:ℝ)+1)^s
def zeta (s:ℕ):ℝ:=∑'n,zTerm s n
theorem zetaSum {s:ℕ} (H:1<s):HasSum (zTerm s) (zeta s):=by
  have A:=Real.summable_one_div_nat_pow.mpr H
  have B:=A.comp_injective (i:=fun n:ℕ=>n+1) (fun a b e=>by dsimp at e;omega)
  apply Summable.hasSum
  change Summable (fun n:ℕ=>1/((n:ℝ)+1)^s)
  simpa [Function.comp_def] using B
theorem zetaPos {s:ℕ} (H:1<s):0<zeta s:=by
  exact (zetaSum H).summable.tsum_pos (fun n=>by unfold zTerm;positivity) 0 (by norm_num [zTerm])
def boseMoment (m:ℕ) (t:ℝ):ℝ:=t^m/(Real.exp t-1)
def mode (m n:ℕ) (t:ℝ):ℝ:=t^m*Real.exp (-(((n:ℝ)+1)*t))
theorem modeEval (m n:ℕ):
    (∫t in Ioi (0:ℝ),mode m n t)=(m.factorial:ℝ)*zTerm (m+1) n:=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=((m:ℝ)+1)) (r:=((n:ℝ)+1)) (by positivity) (by positivity)
  have X:(1/((n:ℝ)+1))^((m:ℝ)+1)=(1/((n:ℝ)+1))^(m+1:ℕ):=by
    rw [show (m:ℝ)+1=((m+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
  simp_rw [add_sub_cancel_right,Real.rpow_natCast] at E
  rw [X,Real.Gamma_nat_eq_factorial] at E
  unfold mode zTerm;rw [E];simp [one_div,inv_pow,mul_comm]
theorem modeSum {t:ℝ} (T:0<t) (m:ℕ):HasSum (fun n:ℕ=>mode m n t) (boseMoment m t):=by
  let q:=Real.exp (-t)
  have P:0<q:=Real.exp_pos _
  have L:q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have M:∀n:ℕ,t^m*q*q^n=mode m n t:=by
    intro n;unfold mode q;rw [←Real.exp_natCast_mul,mul_assoc,←Real.exp_add];congr 2;ring
  have E:=(hasSum_geometric_of_lt_one P.le L).mul_left (t^m*q)
  simp_rw [M] at E
  convert E using 1
  unfold boseMoment q;rw [Real.exp_neg]
  have X:1<Real.exp t:=Real.one_lt_exp_iff.mpr T
  field_simp <;>ring
theorem bose_eval (m:ℕ) (M:0<m):
    (∫t in Ioi (0:ℝ),boseMoment m t)=(m.factorial:ℝ)*zeta (m+1):=by
  have S:=zetaSum (s:=m+1) (by omega)
  have I(n:ℕ):IntegrableOn (mode m n) (Ioi (0:ℝ)):=by
    apply Integrable.of_integral_ne_zero;rw [modeEval];unfold zTerm;positivity
  have J(n:ℕ):(∫t in Ioi (0:ℝ),‖mode m n t‖)=(m.factorial:ℝ)*zTerm (m+1) n:=by
    rw [←modeEval];apply setIntegral_congr_fun measurableSet_Ioi;intro t T
    change ‖mode m n t‖=mode m n t
    rw [Real.norm_eq_abs,abs_of_nonneg];unfold mode;positivity [T.out]
  have E:=hasSum_integral_of_summable_integral_norm I (by simpa only [J] using (S.mul_left (m.factorial:ℝ)).summable)
  have F:(∫t in Ioi (0:ℝ),∑'n,mode m n t)=∫t in Ioi (0:ℝ),boseMoment m t:=
    setIntegral_congr_fun measurableSet_Ioi (fun t T=>(modeSum T m).tsum_eq)
  rw [F] at E;simp only [modeEval] at E
  exact E.unique (S.mul_left (m.factorial:ℝ))
theorem bose_L1 (m:ℕ) (M:0<m):IntegrableOn (boseMoment m) (Ioi (0:ℝ)):=by
  apply Integrable.of_integral_ne_zero;rw [bose_eval m M]
  exact mul_ne_zero (by positivity) (zetaPos (by omega)).ne'
theorem bose_nonneg (m:ℕ) {t:ℝ} (T:0<t):0≤boseMoment m t:=by
  unfold boseMoment;exact div_nonneg (pow_nonneg T.le _) (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr T).le)
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.bose_eval
