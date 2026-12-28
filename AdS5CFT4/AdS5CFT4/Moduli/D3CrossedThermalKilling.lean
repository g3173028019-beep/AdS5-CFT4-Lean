import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.CrossedThermalKilling
open Real Matrix Finset Filter
open scoped Matrix BigOperators Topology
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def d(e b:ℝ):ℝ:=1-e^2+b^2
def eta:Mat:=diagonal ![-1,1,1,1]
def F(e b:ℝ):Mat:=!![0,0,0,e;0,0,0,0;0,0,0,b;-e,0,-b,0]
def openMetric(e b:ℝ):Mat:=eta-F e b*eta*F e b
def inverse(e b:ℝ):Mat:=!![-(1+b^2)/d e b,0,e*b/d e b,0;0,1,0,0;e*b/d e b,0,(1-e^2)/d e b,0;0,0,0,(d e b)⁻¹]
theorem actual_DBI_rad(e b:ℝ):-(eta+F e b).det=d e b:=by
 unfold eta F d
 rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,Matrix.diagonal_apply]
 ring
theorem actual_gram(e b:ℝ):
 openMetric e b=!![e^2-1,0,e*b,0;0,1,0,0;e*b,0,1+b^2,0;0,0,0,d e b]:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [openMetric,F,eta,d,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_four] <;>ring
theorem actual_inverse {e b:ℝ}(dp:0<d e b):
 openMetric e b*inverse e b=1 ∧ inverse e b*openMetric e b=1:=by
 rw [actual_gram]
 have H:d e b≠0:=dp.ne'
 constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
  norm_num [inverse,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>field_simp [H] <;>unfold d <;>ring

def p(ω k:ℝ):Fin 4→ℝ:=![-ω,0,k,0]
def nullForm(e b ω k:ℝ):ℝ:=p ω k⬝ᵥ(inverse e b*ᵥp ω k)
def future(e b ω k:ℝ):ℝ:=(inverse e b*ᵥp ω k) 0
theorem actual_null(e b ω k:ℝ):nullForm e b ω k=(-(1+b^2)*ω^2-2*e*b*ω*k+(1-e^2)*k^2)/d e b:=by
 unfold nullForm inverse p Matrix.mulVec dotProduct
 simp [Fin.sum_univ_four]
 ring
theorem actual_future(e b ω k:ℝ):future e b ω k=((1+b^2)*ω+e*b*k)/d e b:=by
 simp [future,inverse,p,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
 ring

def freq(e b k:ℝ):ℝ:=k*(sqrt (d e b)-e*b)/(1+b^2)
lemma future_shift(e b k:ℝ):(1+b^2)*freq e b k+e*b*k=k*sqrt (d e b):=by
 unfold freq
 have H:0<1+b^2:=by positivity
 field_simp [H.ne'] <;>ring
theorem actual_future_null {e b k:ℝ}(dp:0<d e b)(kp:0<k):
 nullForm e b (freq e b k) k=0 ∧ 0<future e b (freq e b k) k:=by
 rw [actual_null,actual_future,future_shift]
 refine ⟨?_,by positivity⟩
 have H:0<1+b^2:=by positivity
 have E:(1+b^2)*(-(1+b^2)*(freq e b k)^2-2*e*b*freq e b k*k+(1-e^2)*k^2)=d e b*k^2-((1+b^2)*freq e b k+e*b*k)^2:=by unfold d;ring
 rw [future_shift,mul_pow,sq_sqrt dp.le] at E
 have Z:-(1+b^2)*(freq e b k)^2-2*e*b*freq e b k*k+(1-e^2)*k^2=0:=(mul_eq_zero.mp (by linarith only [E])).resolve_left H.ne'
 rw [Z,zero_div]

theorem true_negative_Killing {e b k:ℝ}(dp:0<d e b)(en:0≤e)(bn:0≤b)(kp:0<k)(super:1<e^2):freq e b k<0:=by
 have H:d e b<(e*b)^2:=by
  have N:=mul_neg_of_pos_of_neg (show 0<1+b^2 by positivity) (sub_neg.mpr super)
  unfold d
  nlinarith
 have E:sqrt (d e b)<e*b:=(sq_lt_sq₀ (sqrt_nonneg _) (mul_nonneg en bn)).mp (by rw [sq_sqrt dp.le];exact H)
 unfold freq
 exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg kp (sub_neg.mpr E)) (by positivity)
theorem true_zero_Killing {e b k:ℝ}(dp:0<d e b)(en:0≤e)(bn:0≤b)(crit:e^2=1):freq e b k=0:=by
 have E:sqrt (d e b)=e*b:=(sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg en bn)).mp (by rw [sq_sqrt dp.le,mul_pow,crit];simp [d,crit])
 simp [freq,E]
-- Even one actual nonpositive quadratic bosonic mode forbids a finite
-- Gibbs trace relative to this Killing charge, at positive temperature.
theorem bose_partial_trace_lower {β ω:ℝ}(bp:0≤β)(wn:ω≤0)(N:ℕ):
 (N:ℝ)≤∑n∈Finset.range N,exp (-β*(n:ℝ)*ω):=by
 calc _=∑_n∈Finset.range N,(1:ℝ):=by simp
      _≤_:=Finset.sum_le_sum (fun n _=>Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp) (Nat.cast_nonneg n)) wn))
-- Thermal DBI paper's Eq.(3.26)/(5.13) dictates effective coupling
-- λ_eff=λ0√d, where λ0=4π gs N is the microscopic coupling.
def effectiveLambda(e b lam:ℝ):ℝ:=lam*sqrt (d e b)
theorem literal_effective_slope {f:ℝ→ℝ}{s:ℝ}(J:HasDerivAt f s 0)(e b:ℝ):
 HasDerivAt (fun lam=>f (effectiveLambda e b lam)) (s*sqrt (d e b)) 0:=by
 have H:HasDerivAt f s (effectiveLambda e b 0):=by simpa [effectiveLambda] using J
 have G:HasDerivAt (effectiveLambda e b) (sqrt (d e b)) 0:=by
   convert (hasDerivAt_id (0:ℝ)).mul_const (sqrt (d e b)) using 1 <;> first | rfl | (simp [effectiveLambda])
 exact H.comp 0 G
theorem explicit_B_slope {f:ℝ→ℝ}{s:ℝ}(J:HasDerivAt f s 0)(sn:s≠0):
 deriv (fun lam=>f (effectiveLambda 0 (sqrt 3) lam)) 0≠deriv f 0:=by
 rw [(literal_effective_slope J 0 (sqrt 3)).deriv,J.deriv]
 have D:d 0 (sqrt 3)=4:=by unfold d;rw [sq_sqrt (by norm_num:0≤(3:ℝ))];norm_num
 rw [D,show sqrt 4=2 by norm_num]
 intro H
 apply sn;linarith
#print axioms actual_DBI_rad
#print axioms actual_inverse
#print axioms actual_future_null
#print axioms true_negative_Killing
#print axioms true_zero_Killing
#print axioms bose_partial_trace_lower
#print axioms explicit_B_slope
end AdS5CFT4.Moduli.CrossedThermalKilling
