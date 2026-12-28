import AdS5CFT4.Protected.GiantHHLAngles
/-! Recovery of the original quartic and off-diagonal cubic orbit
moments. The measure is the previously implemented normalized phase and
wrapped Hopf volume. The derivative harmonic is taken before integration. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Real MeasureTheory intervalIntegral
open scoped Interval
lemma realCosPower : (∫ φ in 0..(2*π),cos φ^4)=3*π/4 :=by
 rw [show (4:ℕ)=2+2 by norm_num,integral_cos_pow,integral_cos_sq]
 simp;ring
lemma realSinPower : (∫ φ in 0..(2*π),sin φ^4)=3*π/4 :=by
 rw [show (4:ℕ)=2+2 by norm_num,integral_sin_pow,integral_sin_sq]
 simp;ring
lemma circleCos3 : (∫ φ in 0..(2*π),cos φ^3)=0:=by rw [show (3:ℕ)=1+2 by norm_num,integral_cos_pow];simp [integral_cos]
lemma circleSin3 : (∫ φ in 0..(2*π),sin φ^3)=0:=by rw [show (3:ℕ)=1+2 by norm_num,integral_sin_pow];simp [integral_sin]
lemma circle4 {f:ℝ→ℝ}(hf:Continuous f)(h₁:(∫t in 0..(2*π),f t)=0)
 (h₂:(∫t in 0..(2*π),f t^2)=π)(h₃:(∫t in 0..(2*π),f t^3)=0)
 (h₄:(∫t in 0..(2*π),f t^4)=3*π/4)(a b c d e:ℂ):
 circular (fun t=>a*(f t:ℂ)^4+b*(f t:ℂ)^3+c*(f t:ℂ)^2+d*(f t:ℂ)+e)=3*a/8+c/2+e:=by
 have H(k:ℕ)(z:ℂ):IntervalIntegrable (fun t=>z*(f t:ℂ)^k) volume 0 (2*π):=by
  apply Continuous.intervalIntegrable;exact continuous_const.mul ((Complex.continuous_ofReal.comp hf).pow k)
 have J:IntervalIntegrable (fun t=>d*(f t:ℂ)) volume 0 (2*π):=by simpa using H 1 d
 rw [circular,intervalIntegral.integral_add ((((H 4 a).add (H 3 b)).add (H 2 c)).add J) intervalIntegrable_const,
   intervalIntegral.integral_add (((H 4 a).add (H 3 b)).add (H 2 c)) J,
   intervalIntegral.integral_add ((H 4 a).add (H 3 b)) (H 2 c),
   intervalIntegral.integral_add (H 4 a) (H 3 b)]
 simp_rw [intervalIntegral.integral_const_mul,←Complex.ofReal_pow,intervalIntegral.integral_ofReal,h₁,h₂,h₃,h₄,intervalIntegral.integral_const]
 simp [Algebra.smul_def] <;>push_cast<;>field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]<;>ring
lemma cos4(a b c d e:ℂ):circular (fun φ=>a*(cos φ:ℂ)^4+b*(cos φ:ℂ)^3+c*(cos φ:ℂ)^2+d*(cos φ:ℂ)+e)=3*a/8+c/2+e:=by
 apply circle4 continuous_cos (by simp [integral_cos]) (by simp) circleCos3 realCosPower
lemma sin4(a b c d e:ℂ):circular (fun φ=>a*(sin φ:ℂ)^4+b*(sin φ:ℂ)^3+c*(sin φ:ℂ)^2+d*(sin φ:ℂ)+e)=3*a/8+c/2+e:=by
 apply circle4 continuous_sin (by simp [integral_sin]) (by simp) circleSin3 realSinPower
lemma hopf4(a b c:ℂ):hopf (fun χ=>a+b*(cos χ:ℂ)^2+c*(cos χ:ℂ)^4)=a+b/2+c/3:=by
 let F:=fun χ:ℝ=>-a*(cos χ:ℂ)^2-b*(cos χ:ℂ)^4/2-c*(cos χ:ℂ)^6/3
 have D(χ:ℝ):HasDerivAt F (((2*sin χ*cos χ:ℝ):ℂ)*(a+b*(cos χ:ℂ)^2+c*(cos χ:ℂ)^4)) χ:=by
  have dc:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin χ:ℂ)) χ:=by simpa using (hasDerivAt_cos χ).ofReal_comp
  convert ((((dc.pow 2).const_mul (-a)).sub (((dc.pow 4).const_mul b).div_const 2)).sub (((dc.pow 6).const_mul c).div_const 3)) using 1 <;>dsimp [F]<;>push_cast<;>ring
 rw [hopf,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun χ _=>D χ) (by apply Continuous.intervalIntegrable;fun_prop)]
 simp [F];ring
/-- Three independently integrated normalized angular measures. -/
theorem orbit_four(a b c d e f g h:ℂ):
 orbit (fun φ χ α=>linearHarm a b φ χ α*linearHarm c d φ χ α*
   linearHarm e f φ χ α*linearHarm g h φ χ α)=
 3*a*c*e*g/8-(a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)/8+b*d*f*h/8:=by
 unfold orbit
 have phase (χ α:ℝ):circular (fun φ=>linearHarm a b φ χ α*linearHarm c d φ χ α*
   linearHarm e f φ χ α*linearHarm g h φ χ α)=
   3*a*c*e*g/8-(a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)*(cos χ:ℂ)^2*(sin α:ℂ)^2/2+
   b*d*f*h*(cos χ:ℂ)^4*(sin α:ℂ)^4:=by
  let y:ℂ:=Complex.I*(cos χ:ℂ)*(sin α:ℂ)
  let P:=a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g
  have I:=cos4 (a*c*e*g) ((a*c*e*h+a*c*f*g+a*d*e*g+b*c*e*g)*y) (P*y^2)
    ((a*d*f*h+b*c*f*h+b*d*e*h+b*d*f*g)*y^3) (b*d*f*h*y^4)
  rw [show (fun φ=>linearHarm a b φ χ α*linearHarm c d φ χ α*linearHarm e f φ χ α*linearHarm g h φ χ α)=
    (fun φ=>a*c*e*g*(cos φ:ℂ)^4+((a*c*e*h+a*c*f*g+a*d*e*g+b*c*e*g)*y)*(cos φ:ℂ)^3+(P*y^2)*(cos φ:ℂ)^2
      +((a*d*f*h+b*c*f*h+b*d*e*h+b*d*f*g)*y^3)*(cos φ:ℂ)+(b*d*f*h*y^4)) by
    funext φ;unfold linearHarm y P;ring] 
  rw [I];unfold y P
  have ii:=Complex.I_sq
  linear_combination (norm:=ring_nf)
    ((a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)*(cos χ:ℂ)^2*(sin α:ℂ)^2/2)*ii
    + (b*d*f*h*(cos χ:ℂ)^4*(sin α:ℂ)^4)*(Complex.I^2-1)*ii
 simp_rw [phase]
 have middle (χ:ℝ):circular (fun α=>3*a*c*e*g/8-(a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)*(cos χ:ℂ)^2*(sin α:ℂ)^2/2+
   b*d*f*h*(cos χ:ℂ)^4*(sin α:ℂ)^4)=
   3*a*c*e*g/8-(a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)*(cos χ:ℂ)^2/4+
   3*b*d*f*h*(cos χ:ℂ)^4/8:=by
  convert sin4 (b*d*f*h*(cos χ:ℂ)^4) 0
   (-(a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)*(cos χ:ℂ)^2/2) 0 (3*a*c*e*g/8) using 1
  · congr 1;funext α;ring
  · ring
 simp_rw [middle]
 convert hopf4 (3*a*c*e*g/8) (-(a*c*f*h+a*d*e*h+a*d*f*g+b*c*e*h+b*c*f*g+b*d*e*g)/4) (3*b*d*f*h/8) using 1
 · congr 1;funext χ;ring
 · ring
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.orbit_four
