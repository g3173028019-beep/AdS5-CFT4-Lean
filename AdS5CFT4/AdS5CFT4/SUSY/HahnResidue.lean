import AdS5CFT4.SUSY.HahnVerticalProfile

/-! # Exact spin-two Hahn shift of the twist-four log-U residue
At the first external double pole s=4, u=−t and q=t/2. The even degree-two
polynomial orthogonal to the identity Hahn wave is q²+4/9. A *pointwise*
shift of the actual Gamma integrand proves its full dependence on log V.
Only the Mellin/OPE interpretation of the extracted pole is external. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open BetaContour StrongIntegrated AdS4CFT3.MellinContactDoubleFourier

def W (a b v t:ℝ):=phase t v*(pair a b t)^2
def polyLog (A B:ℝ)(v:ℝ):ℂ:=∫t,W 2 2 v t*((A:ℂ)+B*((freq t)^2+4/9))

theorem W_int {a b:ℝ}(A:0<a)(B:0<b)(v:ℝ):Integrable (W a b v):=by
  let C:=‖(Gamma (a+b):ℂ)‖*∫t,‖profile a b t‖
  have bound (t:ℝ):‖pair a b t‖≤C:=by
    rw [pair_ft A B,norm_mul];exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ t) (norm_nonneg _)
  apply ((pair_int A B).norm.mul_const C).mono' (Continuous.aestronglyMeasurable
    (by unfold W;exact (by unfold phase;fun_prop:Continuous (fun t:ℝ↦phase t v)).mul ((pair_cont A B).pow 2)))
  filter_upwards with t
  unfold W;rw [norm_mul,phase_norm,one_mul,norm_pow,pow_two]
  exact mul_le_mul_of_nonneg_left (bound t) (norm_nonneg _)

theorem shifted {a b:ℝ}(A:0<a)(B:0<b)(t:ℝ):
    pair (a+1) b t=((a:ℂ)+freq t)*pair a b t ∧
    pair a (b+1) t=((b:ℂ)-freq t)*pair a b t:=by
  have p:(a:ℂ)+freq t≠0:=by intro h;have H:=congrArg Complex.re h;simp [freq] at H;linarith
  have q:(b:ℂ)-freq t≠0:=by intro h;have H:=congrArg Complex.re h;simp [freq] at H;linarith
  unfold pair;push_cast
  rw [show (a:ℂ)+1+freq t=((a:ℂ)+freq t)+1 by ring,show (b:ℂ)+1-freq t=((b:ℂ)-freq t)+1 by ring,
    Complex.Gamma_add_one _ p,Complex.Gamma_add_one _ q];constructor <;> ring

theorem hahn2 (v t:ℝ):
    W 2 2 v t*((freq t)^2+4/9)=(W 4 2 v t+W 2 4 v t-2*W 3 3 v t)/90:=by
  have a:=shifted (a:=2) (b:=2) (by norm_num) (by norm_num) t
  have b:=shifted (a:=3) (b:=2) (by norm_num) (by norm_num) t
  have c:=shifted (a:=2) (b:=3) (by norm_num) (by norm_num) t
  norm_num at a b c
  unfold W;rw [b.1,c.2,b.2,a.1,a.2];ring

theorem projection (A B v:ℝ):
    polyLog A B v=(A:ℂ)*wave 2 2 v+B/90*(Complex.exp (-v)+Complex.exp v-2)*wave 3 3 v:=by
  have X:=W_int (a:=2) (b:=2) (by norm_num) (by norm_num) v
  have Y:=W_int (a:=4) (b:=2) (by norm_num) (by norm_num) v
  have Z:=W_int (a:=2) (b:=4) (by norm_num) (by norm_num) v
  have T:=W_int (a:=3) (b:=3) (by norm_num) (by norm_num) v
  have E (t:ℝ):W 2 2 v t*((A:ℂ)+B*(freq t^2+4/9))=(A:ℂ)*W 2 2 v t+
      (B/90:ℂ)*(W 4 2 v t+W 2 4 v t-2*W 3 3 v t):=by
    linear_combination (B:ℂ)*hahn2 v t
  have J:Integrable (fun t↦W 4 2 v t+W 2 4 v t-2*W 3 3 v t):=(Y.add Z).sub (T.const_mul _)
  unfold polyLog;simp_rw [E];rw [integral_add (X.const_mul _) (J.const_mul _),integral_const_mul,integral_const_mul]
  have U:Integrable (fun t↦W 4 2 v t+W 2 4 v t):=Y.add Z
  rw [integral_sub U (T.const_mul _),integral_add Y Z,integral_const_mul]
  change (A:ℂ)*wave 2 2 v+B/90*(wave 4 2 v+wave 2 4 v-2*wave 3 3 v)=_
  have D:=change_line (n:=3) (a:=1) (by norm_num) (by norm_num) v
  have F:=change_line (n:=3) (a:= -1) (by norm_num) (by norm_num) v
  norm_num at D F;rw [D,F];push_cast;ring

theorem wave20 :wave 2 2 0=9/35:=by
  rw [origin (by norm_num)];norm_num [show Gamma 4=6 by norm_num [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial],show Gamma 8=5040 by norm_num [show (8:ℝ)=((7:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]]
theorem wave30 :wave 3 3 0=400/77:=by
  rw [origin (by norm_num)];norm_num [show Gamma 6=120 by norm_num [show (6:ℝ)=((5:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial],show Gamma 12=39916800 by norm_num [show (12:ℝ)=((11:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]]

#print axioms hahn2
#print axioms projection
end AdS5CFT4.SUSY.Hahn
