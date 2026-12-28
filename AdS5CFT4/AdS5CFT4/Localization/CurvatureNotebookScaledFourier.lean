import AdS5CFT4.Localization.CurvatureNotebookAllgMoments
/-! The genuine inner-radius Laurent Fourier extraction of
the original tilted sinh generator. Any absolute coefficient
sequence is allowed; the actual physical Bessel coefficients
are supplied by the already verified Laurent generation. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.CurvatureContour (z zinv z_ne z_cont zinv_inv int_char char_pow_nat circle_int)
open AdS5CFT4.Localization.SchurGas (circle circle_mass)

def inner(t:ℝ):ℂ:=(1/2:ℂ)*z t
lemma inner_ne(t:ℝ):inner t≠0:=mul_ne_zero (by norm_num) (z_ne t)
lemma inner_norm(t:ℝ):‖inner t‖=1/2:=by
  unfold inner z
  rw [norm_mul,char_norm,mul_one]
  norm_num
@[fun_prop] lemma inner_cont:Continuous inner:=z_cont.const_mul _

def negSeries(c:ℕ→ℂ)(t:ℝ):ℂ:=∑'n:ℕ,c n*char (-(n:ℤ)-1) t
def posSeries(c:ℕ→ℂ)(t:ℝ):ℂ:=∑'n:ℕ,c n*char ((n:ℤ)+1) t

lemma generic_mode_int(c:ℕ→ℂ)(S:Summable (fun n=>‖c n‖))(d:ℤ)(m:ℕ→ℤ):
    (∫t,char d t*(∑'n:ℕ,c n*char (m n) t) ∂circle)=
      ∑'n:ℕ,if d+m n=0 then c n else 0:=by
  let F:ℕ→ℝ→ℂ:=fun n t=>c n*char (d+m n) t
  have A(n:ℕ):Integrable (F n) circle:=by unfold F;exact (circle_int _ (char_cont _)).const_mul _
  have B:Summable (fun n:ℕ=>∫t,‖F n t‖ ∂circle):=by
    have E(n:ℕ):(∫t,‖F n t‖ ∂circle)=‖c n‖:=by
      unfold F
      simp_rw [norm_mul,char_norm,mul_one]
      simp [integral_const,measureReal_def,circle_mass]
    simp_rw [E];exact S
  have E(t:ℝ):char d t*(∑'n:ℕ,c n*char (m n) t)=∑'n:ℕ,F n t:=by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    rw [char_add]
    ring
  simp_rw [E]
  rw [←integral_tsum_of_summable_integral_norm A B]
  apply tsum_congr
  intro n
  unfold F
  rw [integral_const_mul,int_char]
  split_ifs <;>simp

lemma neg_mode_int(c:ℕ→ℂ)(S:Summable (fun n=>‖c n‖))(d:ℕ):
    (∫t,char ((d:ℤ)+1) t*negSeries c t ∂circle)=c d:=by
  unfold negSeries
  rw [generic_mode_int c S _ (fun n=>-(n:ℤ)-1)]
  rw [tsum_eq_single d]
  · simp
  · intro n N
    have H:(d:ℤ)+1+(-(n:ℤ)-1)≠0:=by omega
    exact if_neg H

lemma pos_mode_zero(c:ℕ→ℂ)(S:Summable (fun n=>‖c n‖))(d:ℕ):
    (∫t,char ((d:ℤ)+1) t*posSeries c t ∂circle)=0:=by
  unfold posSeries
  rw [generic_mode_int c S _ (fun n=>(n:ℤ)+1)]
  have H(n:ℕ):(d:ℤ)+1+((n:ℤ)+1)≠0:=by omega
  simp [H]

def cNeg(g φ:ℝ)(n:ℕ):ℂ:=(sourceI (n+1) g φ:ℂ)*((1/2:ℂ)⁻¹)^(n+1)
def cPos(g φ:ℝ)(n:ℕ):ℂ:=(sourceI (n+1) g φ:ℂ)*(-(1/2:ℂ))^(n+1)

lemma cNeg_abs(g φ:ℝ)(G:0<g)(H:|φ|<π):Summable (fun n=>‖cNeg g φ n‖):=
  Splus_abs G H (show (1/2:ℂ)≠0 by norm_num)
lemma cPos_abs(g φ:ℝ)(G:0<g)(H:|φ|<π):Summable (fun n=>‖cPos g φ n‖):=by
  have S:=Splus_abs G H (show (-(1/2:ℂ)⁻¹)≠0 by norm_num)
  simpa only [cPos,inv_neg,inv_inv] using S
lemma inner_inverse_pow(t:ℝ)(n:ℕ):
    (inner t)⁻¹^(n+1)=((1/2:ℂ)⁻¹)^(n+1)*char (-(n:ℤ)-1) t:=by
  have E:(inner t)⁻¹=(1/2:ℂ)⁻¹*zinv t:=by
    unfold inner
    rw [zinv_inv]
    field_simp [z_ne t]
  rw [E,mul_pow]
  unfold zinv
  rw [char_pow_nat]
  congr 1
  push_cast
  ring
lemma inner_pow(t:ℝ)(n:ℕ):
    (inner t)^(n+1)=(1/2:ℂ)^(n+1)*char ((n:ℤ)+1) t:=by
  unfold inner z
  rw [mul_pow,char_pow_nat]
  congr 1
  push_cast
  ring
lemma inner_reflected_pow(t:ℝ)(n:ℕ):
    (-(inner t)⁻¹)⁻¹^(n+1)=(-(1/2:ℂ))^(n+1)*char ((n:ℤ)+1) t:=by
  rw [inv_neg,inv_inv]
  unfold inner z
  rw [show -((1/2:ℂ)*char 1 t)=(-(1/2:ℂ))*char 1 t by ring,mul_pow,char_pow_nat]
  congr 1
  push_cast
  ring

theorem inner_laurent(g φ:ℝ)(G:0<g)(H:|φ|<π)(t:ℝ):
    sinhGenerator g φ (inner t)=negSeries (cNeg g φ) t-posSeries (cPos g φ) t:=by
  rw [actual_sinh_laurent g φ G H (inner t) (inner_ne t)]
  unfold Splus negSeries posSeries cNeg cPos
  simp_rw [inner_inverse_pow,inner_reflected_pow,mul_assoc]

lemma negSeries_cont(c:ℕ→ℂ)(S:Summable (fun n=>‖c n‖)):Continuous (negSeries c):=by
  apply continuousOn_univ.mp
  unfold negSeries
  exact continuousOn_tsum (fun n=>((char_cont _).const_mul _).continuousOn) S
    (fun n t _=>by rw [norm_mul,char_norm,mul_one])
lemma posSeries_cont(c:ℕ→ℂ)(S:Summable (fun n=>‖c n‖)):Continuous (posSeries c):=by
  apply continuousOn_univ.mp
  unfold posSeries
  exact continuousOn_tsum (fun n=>((char_cont _).const_mul _).continuousOn) S
    (fun n t _=>by rw [norm_mul,char_norm,mul_one])

theorem actual_generator_moment(g φ:ℝ)(G:0<g)(H:|φ|<π)(n:ℕ):
    (∫t,(inner t)^(n+1)*sinhGenerator g φ (inner t) ∂circle)=(sourceI (n+1) g φ:ℂ):=by
  have N:Integrable (fun t=>char ((n:ℤ)+1) t*negSeries (cNeg g φ) t) circle:=
    circle_int _ ((char_cont _).mul (negSeries_cont _ (cNeg_abs g φ G H)))
  have P:Integrable (fun t=>char ((n:ℤ)+1) t*posSeries (cPos g φ) t) circle:=
    circle_int _ ((char_cont _).mul (posSeries_cont _ (cPos_abs g φ G H)))
  have E(t:ℝ):(inner t)^(n+1)*sinhGenerator g φ (inner t)=
    (1/2:ℂ)^(n+1)*(char ((n:ℤ)+1) t*negSeries (cNeg g φ) t)-
    (1/2:ℂ)^(n+1)*(char ((n:ℤ)+1) t*posSeries (cPos g φ) t):=by
    rw [inner_laurent g φ G H,inner_pow];ring
  simp_rw [E]
  have A1:Integrable (fun t=>(1/2:ℂ)^(n+1)*(char ((n:ℤ)+1) t*negSeries (cNeg g φ) t)) circle:=N.const_mul _
  have A2:Integrable (fun t=>(1/2:ℂ)^(n+1)*(char ((n:ℤ)+1) t*posSeries (cPos g φ) t)) circle:=P.const_mul _
  rw [integral_sub A1 A2,integral_const_mul,integral_const_mul,
    neg_mode_int _ (cNeg_abs g φ G H),pos_mode_zero _ (cPos_abs g φ G H)]
  unfold cNeg
  rw [mul_zero,sub_zero,inv_pow]
  have A:((1/2:ℂ)^(n+1))≠0:=pow_ne_zero _ (by norm_num)
  field_simp [A]

#print axioms generic_mode_int
#print axioms actual_generator_moment
end AdS5CFT4.Localization.CurvatureNotebookBessel
