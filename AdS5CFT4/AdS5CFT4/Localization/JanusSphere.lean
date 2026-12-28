import AdS5CFT4.Localization.JanusGaugeFrame
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
/-! # Exactly normalized Janus interface term in the finite-rank sphere integral
Reconstructed from the surviving source fragment. The two hemispheres of
the same SYM use τ₊ and the conjugate of τ₋. Localization and identification
with spatial interface entropy remain physical input (Goto et al. 2005.10833).
-/
open Real MeasureTheory
open scoped ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section
namespace AdS5CFT4.Localization.JanusSphere
open JanusGaugeFrame
def mix (p q:ℍ):ℂ:= -Complex.I*((p:ℂ)-conj (q:ℂ))/2
theorem mix_re (p q:ℍ):(mix p q).re=(p.im+q.im)/2:=by
  unfold mix;rw [Complex.div_ofNat_re];simp [Complex.mul_re]
theorem mix_pos (p q:ℍ):0<(mix p q).re:=by rw [mix_re];positivity
theorem norm_mix (p q:ℍ):‖mix p q‖=‖(p:ℂ)-conj (q:ℂ)‖/2:=by simp [mix,norm_div,norm_mul]
def entropy (N:ℕ) (p q:ℍ):=log ‖Z N (mix p q)‖-(log ‖Z N p.im‖+log ‖Z N q.im‖)/2
theorem logZ {N:ℕ} (N0:0< N) {b:ℂ} (B:0< b.re):
    log ‖Z N b‖=(((N^2-1:ℕ):ℝ)/2)*(log π-log ‖b‖):=by
  have nb:0<‖b‖:=norm_pos_iff.mpr (by intro h;rw [h] at B;simp at B)
  rw [gaussian N0 B,show (((N^2-1:ℕ):ℂ)/2)=((((N^2-1:ℕ):ℝ)/2:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_cpow_real,norm_div,Complex.norm_of_nonneg pi_pos.le,log_rpow (div_pos pi_pos nb),log_div pi_pos.ne' nb.ne']
theorem geometry (p q:ℍ):cosh (dist p q/2)=‖mix p q‖/sqrt (p.im*q.im):=by
  rw [UpperHalfPlane.cosh_half_dist,Complex.dist_eq,norm_mix];ring
theorem finite {N:ℕ} (N0:0< N) (p q:ℍ):
    entropy N p q= -(((N^2-1:ℕ):ℝ)/2)*log (cosh (dist p q/2)):=by
  have M:0<‖mix p q‖:=norm_pos_iff.mpr (by intro E;have P:=mix_pos p q;rw [E] at P;simp at P)
  unfold entropy
  rw [logZ N0 (mix_pos p q),logZ N0 (show 0<(p.im:ℂ).re from p.im_pos),logZ N0 (show 0<(q.im:ℂ).re from q.im_pos),
      Complex.norm_of_nonneg p.im_pos.le,Complex.norm_of_nonneg q.im_pos.le,geometry,
      log_div M.ne' (sqrt_pos.mpr (mul_pos p.im_pos q.im_pos)).ne',log_sqrt (mul_pos p.im_pos q.im_pos).le,
      log_mul p.im_pos.ne' q.im_pos.ne']
  ring
theorem isometric {N:ℕ} (N0:0< N) (g:SL(2,ℝ)) (p q:ℍ):entropy N (g•p) (g•q)=entropy N p q:=by
  rw [finite N0,finite N0,dist_smul]
def ray (a t:ℝ):ℍ:=UpperHalfPlane.mk ⟨a,exp t⟩ (exp_pos t)
theorem vertical {N:ℕ} (N0:0< N) (a t d:ℝ):
    entropy N (ray a (t+d)) (ray a (t-d))= -(((N^2-1:ℕ):ℝ)/2)*log (cosh d):=by
  rw [finite N0,geometry]
  have P:mix (ray a (t+d)) (ray a (t-d))=(((exp (t+d)+exp (t-d))/2:ℝ):ℂ):=by
    apply Complex.ext <;> simp [mix,ray,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> simp only [←Complex.ofReal_add,←Complex.ofReal_sub,Complex.exp_ofReal_re,Complex.exp_ofReal_im] <;> ring
  rw [P,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change _*log ((exp (t+d)+exp (t-d))/2/sqrt (exp (t+d)*exp (t-d)))=_
  have E:exp (t+d)*exp (t-d)=(exp t)^2:=by rw [←exp_add,←exp_natCast_mul];congr 1;norm_num;ring
  rw [E,sqrt_sq_eq_abs,abs_of_pos (exp_pos t),exp_add,exp_sub,cosh_eq,exp_neg]
  congr 2 <;> field_simp [exp_ne_zero] <;> ring
#print axioms finite
#print axioms isometric
#print axioms vertical
end AdS5CFT4.Localization.JanusSphere
