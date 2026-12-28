import AdS5CFT4.SUSY.DetectorBetaReadout

/-! # Absolute two-line convergence before the detector contour is collapsed
The diagonal direction is suppressed by positive beta pairs; an L¹
bound in the relative direction is uniform all along that diagonal.
This licenses Fubini for the physical box and SG, not arbitrary Mellin
polynomials. Local higher-derivative contact terms can fail this test. -/
open Real MeasureTheory Filter FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.Detector
open BetaContour FlatLimit
def P (n m:ℕ)(t:ℝ):=pair (n+1/2) (m+1/2) t

theorem P_int (n m:ℕ):Integrable (P n m):=pair_integrable (by positivity) (by positivity)
theorem P_cont (n m:ℕ):Continuous (P n m):=by
  have X:=funext (pair_ft (a:=(n:ℝ)+1/2) (b:=(m:ℝ)+1/2) (by positivity) (by positivity))
  unfold P;rw [X];exact continuous_const.mul (ft_cont (by positivity) (by positivity))

theorem P_succ (n m:ℕ)(t:ℝ):P (n+1) m t=(n+1-k t)*P n m t ∧
    P n (m+1) t=(m+k t)*P n m t:=by
  unfold P pair k;push_cast
  have R:((n:ℂ)+1/2+freq t)≠0:=by intro e;have Z:=congrArg Complex.re e;simp [freq] at Z;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have S:((m:ℂ)+1/2-freq t)≠0:=by intro e;have Z:=congrArg Complex.re e;simp [freq] at Z;linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [show (n:ℂ)+1+1/2+freq t=((n:ℂ)+1/2+freq t)+1 by ring,
    show (m:ℂ)+1+1/2-freq t=((m:ℂ)+1/2-freq t)+1 by ring,
    Complex.Gamma_add_one _ R,Complex.Gamma_add_one _ S]
  constructor <;>ring

theorem outer_weight (t:ℝ):k t^2*beta t=P 0 2 t-P 0 1 t ∧
    k t^2*(1-k t)*beta t=P 1 2 t-P 1 1 t:=by
  have A:P 0 0 t=beta t:=by simp [P,beta_pair]
  have U:=(P_succ 0 0 t).2;have V:=(P_succ 0 1 t).2
  have W:=(P_succ 0 1 t).1;have X:=(P_succ 0 2 t).1
  norm_num at U V W X;rw [X,W,V,U,A];constructor <;>ring

theorem mod_int' (n m:ℕ)(v:ℝ):Integrable (fun t↦(P n (m+1) t-P n m t)*T t v):=by
  have A:=((P_int n (m+1)).sub (P_int n m)).norm.mul_const (exp (v/2))
  apply A.mono' (((P_cont n _).sub (P_cont n _)).mul (by unfold T k freq;fun_prop)).aestronglyMeasurable
  filter_upwards with t;change ‖(P n (m+1) t-P n m t)*T t v‖≤_;rw [norm_mul,Tnorm];rfl

def density (m:ℕ)(v t:ℝ):=if m=1 then 16*((P 1 2 t-P 1 1 t)*T t v) else 128*((P 0 2 t-P 0 1 t)*T t v)
theorem density_int (m:ℕ)(v:ℝ):Integrable (density m v):=by
  by_cases h:m=1
  · apply ((mod_int' 1 1 v).const_mul (16:ℂ)).congr;filter_upwards with t;simp [density,h]
  · apply ((mod_int' 0 1 v).const_mul (128:ℂ)).congr;filter_upwards with t;simp [density,h]
theorem density_cont (m:ℕ)(v:ℝ):Continuous (density m v):=by
  unfold density;split_ifs <;>exact continuous_const.mul (((P_cont _ _).sub (P_cont _ _)).mul (by unfold T k freq;fun_prop))

theorem physical (t x v:ℝ):weak (a x) (b t x)*K (a x) (b t x) v=density 2 v t*fiber 2 (4*t) x ∧
    sg (a x) (b t x)*K (a x) (b t x) v=density 1 v t*fiber 1 (4*t) x:=by
  rw [(products t x v).1,(products t x v).2]
  norm_num [density,←(outer_weight t).1,←(outer_weight t).2]
  unfold a b fiber line;constructor <;>ring

theorem line_sq (x:ℝ):‖line 1 x‖^2=‖line 2 x‖:=by simp [line,norm_div,norm_pow]
theorem bound (t x:ℝ){m:ℕ}(h:m=1 ∨ m=2):
    ‖fiber m t x‖≤‖line 2 x‖+‖line 2 (t-x)‖:=by
  rcases h with rfl|rfl
  · rw [fiber,norm_mul,←line_sq,←line_sq];nlinarith [sq_nonneg (‖line 1 x‖-‖line 1 (t-x)‖),sq_nonneg ‖line 1 x‖,sq_nonneg ‖line 1 (t-x)‖]
  · rw [fiber,norm_mul];have N:=mul_le_of_le_one_right (norm_nonneg (line 2 x)) (amp (t-x));linarith [norm_nonneg (line 2 (t-x))]

#print axioms physical
#print axioms bound
end AdS5CFT4.SUSY.Detector
