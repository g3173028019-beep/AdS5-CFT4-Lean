import AdS5CFT4.SUSY.MarginalSpinGauss
import AdS5CFT4.SUSY.DolanOsborn
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Literal principal-power and phase chart for the physical
Euclidean cross ratios z=r exp(i θ), zbar=r exp(−i θ).
The angular formula below uses the actual existing DO function,
not an independent postulated angular expansion. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Blocks
open scoped Topology ComplexConjugate
def cis(θ:ℝ):ℂ:=Complex.exp ((θ:ℂ)*Complex.I)
def circle(r θ:ℝ):ℂ:=(r:ℂ)*cis θ
lemma cis_add(a b:ℝ):cis (a+b)=cis a*cis b:=by
 unfold cis;rw [←Complex.exp_add]
 push_cast;ring
lemma cis_neg(θ:ℝ):conj (cis θ)=cis (-θ):=by
 unfold cis
 rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
 push_cast;ring
lemma cis_norm(θ:ℝ):‖cis θ‖=1:=Complex.norm_exp_ofReal_mul_I θ
lemma cis_im(θ:ℝ):(cis θ).im=Real.sin θ:=by
 unfold cis
 rw [Complex.exp_mul_I]
 simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero]
 simp [←Complex.ofReal_cos,←Complex.ofReal_sin]
lemma circle_norm{r:ℝ}(hr:0≤r)(θ:ℝ):‖circle r θ‖=r:=by
 rw [circle,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,cis_norm,mul_one]

theorem circle_cpow{r θ:ℝ}(hr:0<r)(hθ:-π<θ∧θ≤π)(e:ℝ):
 circle r θ^(e:ℂ)=(r^e:ℝ)*cis (e*θ):=by
 have Z:circle r θ=Complex.exp ((Real.log r:ℂ)+(θ:ℂ)*Complex.I):=by
   unfold circle cis
   rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hr]
 rw [Z,Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),Complex.log_exp (by simpa using hθ.1) (by simpa using hθ.2),
    show (((Real.log r:ℂ)+(θ:ℂ)*Complex.I)*(e:ℂ))=
     ((Real.log r*e:ℝ):ℂ)+((e*θ:ℝ):ℂ)*Complex.I by push_cast;ring,
    Complex.exp_add,←Complex.ofReal_exp,←Real.rpow_def_of_pos hr]
 rfl
lemma circle_nat_pow(r θ:ℝ)(n:ℕ):circle r θ^n=(r^n:ℝ)*cis (n*θ):=by
 induction n with
 | zero=>simp [cis]
 | succ n ih=>
   rw [pow_succ,ih,show ((n+1:ℕ):ℝ)*θ=(n:ℝ)*θ+θ by push_cast;ring,cis_add,pow_succ]
   unfold circle
   push_cast;ring

def seedCell(h s r θ:ℝ)(n:ℕ):ℂ:=
 (r^h*coeff h s n*r^n:ℝ)*cis ((h+n)*θ)

lemma seedCell_read{r θ:ℝ}(hr:0<r)(hθ:-π<θ∧θ≤π)(h s:ℝ)(n:ℕ):
 circle r θ^(h:ℂ)*((coeff h s n:ℂ)*circle r θ^n)=seedCell h s r θ n:=by
 unfold seedCell
 rw [circle_cpow hr hθ,circle_nat_pow,show (h+(n:ℝ))*θ=h*θ+(n:ℝ)*θ by ring,cis_add]
 push_cast
 ring

theorem actual_circle_seed{h:ℝ}(hh:0<h)(s:ℝ){r θ:ℝ}(hr:0<r)(hr1:r<1)(hθ:-π<θ∧θ≤π):
 HasSum (seedCell h s r θ) (seed s s h (circle r θ)):=by
 have Z:‖circle r θ‖<1:=by rwa [circle_norm hr.le]
 have H:=actual_mixedGauss_sum hh s Z
 have J:=H.mul_left (circle r θ^(h:ℂ))
 have E:=J.congr_fun (fun n=>(seedCell_read hr hθ h s n).symm)
 simpa only [seed,Complex.ofReal_add] using E
lemma seedCell_norm{h r:ℝ}(hh:0<h)(hr:0≤r)(s θ:ℝ)(n:ℕ):
 ‖seedCell h s r θ n‖=r^h*coeff h s n*r^n:=by
 rw [seedCell,norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg]
 positivity [coeff_nonneg hh s n,rpow_nonneg hr h]
lemma actual_circle_seed_abs{h r:ℝ}(hh:0<h)(hr:0≤r)(hr1:r<1)(s θ:ℝ):
 Summable (fun n=>‖seedCell h s r θ n‖):=by
 simp_rw [seedCell_norm hh hr,mul_assoc]
 exact (actual_mixedGauss_real_summable hh s hr hr1).mul_left (r^h)

#print axioms circle_cpow
#print axioms actual_circle_seed
end AdS5CFT4.SUSY.MarginalSpin
