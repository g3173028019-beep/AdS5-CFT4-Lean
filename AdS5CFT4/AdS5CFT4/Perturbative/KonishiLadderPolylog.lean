import AdS5CFT4.Perturbative.BESBoseMoments
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Actual real polylog power series on |x|<1. For the known finite
Euclidean ladder closed representation (Drummond 1207.3824
Eq3.26), the diagonal difference quotient is evaluated by the
actual differentiated convergent power series. The graph/closed
function identity is physical input; its endpoint asymptotic is
not imported. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter BES
open scoped Topology

def D(s:ℕ)(x:ℝ):ℝ:=∑'n:ℕ,x^n*zTerm s n
def tailD(s:ℕ)(x:ℝ):ℝ:=∑'n:ℕ,x^n*zTerm s (n+1)
def Li(s:ℕ)(x:ℝ):ℝ:=∑'n:ℕ,x^(n+1)*zTerm s n

theorem zUnit(s n:ℕ):0≤zTerm s n ∧ zTerm s n≤1:=by
  unfold zTerm
  exact ⟨by positivity,div_le_one (by positivity) |>.mpr (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))⟩

theorem coeff_bound(s n j:ℕ){R x:ℝ}(R0:0≤R)(P:|x|≤R):
    ‖x^n*zTerm s j‖≤ R^n:=by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (zUnit s j).1]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) P _) (zUnit s j).2 (zUnit s j).1
    (by positivity)).trans_eq (mul_one _)

theorem d_summable(s:ℕ){x:ℝ}(P:|x|<1):Summable (fun n:ℕ=>x^n*zTerm s n):=by
  apply Summable.of_norm_bounded (g:=fun n:ℕ=>|x|^n) (summable_geometric_of_lt_one (abs_nonneg _) P)
  intro n
  exact coeff_bound s n n (abs_nonneg _) le_rfl

theorem lipoly_summable(s:ℕ){x:ℝ}(P:|x|<1):Summable (fun n:ℕ=>x^(n+1)*zTerm s n):=by
  simpa only [pow_succ,mul_assoc,mul_comm x] using (d_summable s P).mul_left x

theorem li_term_deriv(s n:ℕ)(y:ℝ):
    HasDerivAt (fun y:ℝ=>y^(n+1)*zTerm (s+1) n) (y^n*zTerm s n) y:=by
  have A:=((hasDerivAt_pow (n+1) y).mul_const (zTerm (s+1) n))
  apply A.congr_deriv
  unfold zTerm
  push_cast
  rw [pow_succ]
  field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

theorem actual_li_derivative(s:ℕ){x:ℝ}(P:|x|<1):HasDerivAt (Li (s+1)) (D s x) x:=by
  let R:ℝ:=(1+|x|)/2
  have R0:0<R:=by unfold R;positivity
  have R1:R<1:=by unfold R;linarith
  have X:x∈Ioo (-R) R:=abs_lt.mp (by unfold R;linarith)
  have M:Summable (fun n:ℕ=>R^n):=summable_geometric_of_lt_one R0.le R1
  have B(n:ℕ)(y:ℝ)(Y:y∈Ioo (-R) R):‖y^n*zTerm s n‖≤R^n:=
    coeff_bound s n n R0.le (abs_le.mpr ⟨Y.1.le,Y.2.le⟩)
  unfold Li D
  exact hasDerivAt_tsum_of_isPreconnected (g:=fun (n:ℕ) (y:ℝ)=>y^(n+1)*zTerm (s+1) n) (g':=fun n y=>y^n*zTerm s n) (t:=Ioo (-R) R) (y:=x) (y₀:=x) M isOpen_Ioo isPreconnected_Ioo
    (fun n y _=>li_term_deriv s n y) B X (lipoly_summable (s+1) P) X


theorem tail_cont_unit(s:ℕ):
    ContinuousOn (tailD s) (Icc (-(1/2:ℝ)) (1/2)):=by
  unfold tailD
  apply continuousOn_tsum (fun n=>(by fun_prop:Continuous (fun x:ℝ=>x^n*zTerm s (n+1))).continuousOn)
    (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1))
  intro n x H
  exact coeff_bound s n (n+1) (by norm_num) (abs_le.mpr H)

theorem d_split(s:ℕ){x:ℝ}(P:|x|<1):D s x=1+x*tailD s x:=by
  unfold D tailD
  rw [(d_summable s P).tsum_eq_zero_add]
  have E(n:ℕ):x^(n+1)*zTerm s (n+1)=x*(x^n*zTerm s (n+1)):=by rw [pow_succ];ring
  simp_rw [E]
  rw [tsum_mul_left]
  norm_num [zTerm]

theorem d_cont_endpoint(s:ℕ)(H:1<s):ContinuousOn (D s) (Icc 0 1):=by
  unfold D
  apply continuousOn_tsum (fun n=>(by fun_prop:Continuous (fun x:ℝ=>x^n*zTerm s n)).continuousOn) (zetaSum H).summable
  intro n x X
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg X.1 _) (zUnit s n).1)]
  exact mul_le_of_le_one_left (zUnit s n).1 (pow_le_one₀ X.1 X.2)

theorem d_one(s:ℕ):D s 1=zeta s:=by simp [D,zeta]

#print axioms actual_li_derivative
#print axioms d_split
#print axioms d_cont_endpoint
end AdS5CFT4.Perturbative.KonishiLadder
