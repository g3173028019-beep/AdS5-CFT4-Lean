import AdS5CFT4.Localization.ChiralBesselRecurrence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Oriented Laurent moments of the essential Bethe integrating factor
The two exponentials are expanded under an actual angular integral with
a summable double majorant. Orthogonality leaves an infinite diagonal,
not a postulated Bessel generating function. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso.Angular
open Complex MeasureTheory Filter Set
open scoped Topology
set_option linter.unusedSimpArgs false
def ch (k:ℤ) (x:ℝ):=Complex.exp (((k:ℂ)*I)*x)
def avg (f:ℝ→ℂ):=(((2*Real.pi:ℝ):ℂ))⁻¹ * ∫θ in (0:ℝ)..2*Real.pi,f θ
theorem char_add (k l:ℤ) (x:ℝ):ch (k+l) x=ch k x*ch l x:=by
  unfold ch;rw [←Complex.exp_add];push_cast;ring_nf
theorem char_pow (k:ℤ) (m:ℕ) (x:ℝ):(ch k x)^m=ch (m*k) x:=by
  unfold ch;rw [←Complex.exp_natCast_mul];push_cast;ring_nf
theorem char_norm (k:ℤ) (x:ℝ):‖ch k x‖=1:=by
  unfold ch;rw [show (k:ℂ)*I*x=(((k:ℝ)*x:ℝ):ℂ)*I by push_cast;ring,Complex.norm_exp_ofReal_mul_I]
theorem moment (k:ℤ):avg (ch k)=if k=0 then 1 else 0:=by
  by_cases H:k=0
  · subst k;simp [avg,ch,Real.pi_ne_zero,Complex.ofReal_ne_zero];field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · have NZ:(k:ℂ)*I≠0:=mul_ne_zero (by exact_mod_cast H) I_ne_zero
    unfold avg ch;rw [integral_exp_mul_complex NZ,if_neg H]
    rw [show (k:ℂ)*I*(↑(2*Real.pi):ℂ)=k*(2*(Real.pi:ℂ)*I) by push_cast;ring,
      Complex.exp_int_mul_two_pi_mul_I];simp
theorem avg_const_mul (c:ℂ) (f:ℝ→ℂ):avg (fun x=>c*f x)=c*avg f:=by unfold avg;rw [intervalIntegral.integral_const_mul];ring

def coeff (a:ℂ) (m:ℕ):=a^m/(m.factorial:ℂ)
theorem coeff_sum (a:ℂ):HasSum (coeff a) (Complex.exp a):=by
  rw [Complex.exp_eq_exp_ℂ];exact NormedSpace.expSeries_div_hasSum_exp _
theorem coeff_norm (a:ℂ) (m:ℕ):‖coeff a m‖=‖a‖^m/(m.factorial:ℝ):=by simp [coeff,Complex.norm_natCast]
def term (J:ℕ) (a b:ℂ) (p:ℕ×ℕ) (x:ℝ):=coeff a p.1*coeff b p.2*ch (J+p.1-p.2:ℤ) x
def weight (J:ℕ) (a b:ℂ) (x:ℝ):=ch J x*Complex.exp (a*ch 1 x+b*ch (-1) x)

theorem double_sum (J:ℕ) (a b:ℂ) (x:ℝ):HasSum (fun p=>term J a b p x) (weight J a b x):=by
  let u:=a*ch 1 x;let v:=b*ch (-1) x
  have hs (z:ℂ):Summable (fun m=>‖coeff z m‖):=by simpa only [coeff_norm] using Real.summable_pow_div_factorial ‖z‖
  have G:=((coeff_sum u).mul (coeff_sum v) (summable_mul_of_summable_norm (hs u) (hs v))).mul_left (ch J x)
  have E:(fun p:ℕ×ℕ=>ch J x*(coeff u p.1*coeff v p.2))=(fun p=>term J a b p x):=by
    funext ⟨m,n⟩;dsimp [u,v,coeff,term];rw [mul_pow,mul_pow,char_pow,char_pow]
    rw [show (↑J+↑m-↑n:ℤ)=(J:ℤ)+↑m*1+↑n*(-1) by ring,char_add,char_add];ring
  rw [E] at G;simpa only [weight,Complex.exp_add,u,v] using G

theorem integrated (J:ℕ) (a b:ℂ):HasSum (fun p=>avg (term J a b p)) (avg (weight J a b)):=by
  let B (p:ℕ×ℕ):=(‖a‖^p.1/p.1.factorial)*(‖b‖^p.2/p.2.factorial)
  have H:Summable B:=(Real.summable_pow_div_factorial ‖a‖).mul_of_nonneg (Real.summable_pow_div_factorial ‖b‖)
    (fun _=>by positivity) (fun _=>by positivity)
  have Q:=intervalIntegral.hasSum_integral_of_dominated_convergence (a:=(0:ℝ)) (b:=2*Real.pi)
    (μ:=volume) (F:=term J a b) (f:=weight J a b) (fun p _=>B p)
    (fun p=>by unfold term ch;fun_prop)
    (fun p=>Eventually.of_forall (fun x _=>by simp only [term,norm_mul,char_norm,coeff_norm,mul_one,B];rfl))
    (Eventually.of_forall (fun _ _=>H)) (by apply Continuous.intervalIntegrable;fun_prop)
    (Eventually.of_forall (fun x _=>double_sum J a b x))
  exact Q.mul_left _

theorem diagonal (J:ℕ) (a b:ℂ):HasSum (fun n=>coeff a n*coeff b (n+J)) (avg (weight J a b)):=by
  apply (integrated J a b).prod_fiberwise
  intro m
  have A n:avg (term J a b (m,n))=if n=m+J then coeff a m*coeff b (m+J) else 0:=by
    change avg (fun x=>_*ch _ x)=_;rw [avg_const_mul,moment]
    by_cases h:n=m+J
    · subst n;rw [if_pos (show (↑J+↑m-↑(m+J):ℤ)=0 by omega)];simp
    · simp [h,show (↑J+↑m-↑n:ℤ)≠0 by omega]
  simp_rw [A];exact hasSum_ite_eq _ _
theorem real_moment (J:ℕ) (a b:ℝ):avg (weight J a b)=
    (b:ℂ)^J*(AdS5CFT4.Localization.WilsonChiralBessel.thick J (a*b):ℝ):=by
  rw [←(diagonal J a b).tsum_eq,AdS5CFT4.Localization.WilsonChiralBessel.thick,Complex.ofReal_tsum,←tsum_mul_left]
  apply tsum_congr;intro k;unfold coeff;push_cast;rw [pow_add,mul_pow];ring
end AdS5CFT4.Perturbative.Basso.Angular
#print axioms AdS5CFT4.Perturbative.Basso.Angular.real_moment
