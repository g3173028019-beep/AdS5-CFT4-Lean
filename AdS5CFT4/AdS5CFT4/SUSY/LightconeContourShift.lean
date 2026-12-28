import AdS5CFT4.SUSY.LightconeContactLimit

/-! # Identification with the local Mellin-Hahn coefficient
The surviving contour is originally Re q=2/3, not Re q=0. A tilt of
the two different real Euler profiles proves the contour translation,
including its V-dependent prefactor and all horizontal derivative marks. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Lightcone
open BetaContour StrongIntegrated Schwinger AdS4CFT3.MellinContactDoubleFourier

def mixedWave (a b d v:ℝ):ℂ:=∫y,phase y v*pair a b y*pair a d y

theorem mixed_glue {a b d:ℝ}(A:0<a)(B:0<b)(D:0<d)(v:ℝ):
    mixedWave a b d v=(Gamma (a+b):ℂ)*(Gamma (a+d):ℂ)*(∫t,profile a d t*profile b a (t+v)):=by
  have H:=ComplexBeta.glue (A:=(a:ℂ)) A B D v
  rw [←Complex.ofReal_add,←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at H
  exact H

theorem tilt (a b h t:ℝ):profile (a+h) (b-h) t=Complex.exp ((h*t:ℝ):ℂ)*profile a b t:=by
  unfold profile L;rw [←Complex.exp_add];congr 1;push_cast
  have H:((X t:ℂ)-(Y t:ℂ))=t:=by exact_mod_cast logit t
  linear_combination (h:ℂ)*H

theorem mix_shift {a b d h:ℝ}(A:0<a)(B:0<b)(D:0<d)(A':0<a+h)(B':0<b-h)(D':0<d-h)(v:ℝ):
    mixedWave (a+h) (b-h) (d-h) v=Complex.exp ((-h*v:ℝ):ℂ)*mixedWave a b d v:=by
  rw [mixed_glue A' B' D',mixed_glue A B D,show a+h+(b-h)=a+b by ring,show a+h+(d-h)=a+d by ring]
  have E (t:ℝ):profile (a+h) (d-h) t*profile (b-h) (a+h) (t+v)=
      Complex.exp ((-h*v:ℝ):ℂ)*(profile a d t*profile b a (t+v)):=by
    rw [tilt,show profile (b-h) (a+h) (t+v)=Complex.exp ((-h*(t+v):ℝ):ℂ)*profile b a (t+v) by
      simpa only [←sub_eq_add_neg,sub_neg_eq_add] using tilt b a (-h) (t+v)]
    rw [show Complex.exp ((-h*v:ℝ):ℂ)=Complex.exp ((h*t:ℝ):ℂ)*Complex.exp ((-h*(t+v):ℝ):ℂ) by
      rw [←Complex.exp_add];congr 1;push_cast;ring];ring
  simp_rw [E];rw [integral_const_mul];ring

theorem rise_zero (n:ℕ):rise 0 (n+1)=0:=by induction n with | zero=>simp [rise] | succ n h=>simp only [rise] at *;rw [h,zero_mul]

theorem wave_mark (j:ℕ)(v:ℝ):mixedWave 2 2 (2+j) v=∫y,Hahn.W 2 2 v y*rise (2-freq y) j:=by
  unfold mixedWave Hahn.W
  apply integral_congr_ae;filter_upwards with y
  have z:0<((2:ℂ)-freq y).re:=by norm_num [freq]
  have h:pair 2 (2+j) y=pair 2 2 y*rise (2-freq y) j:=by
    unfold pair;push_cast;rw [show (2:ℂ)+j-freq y=2-freq y+j by ring,recurrent z];ring
  rw [h];ring

theorem powPhase (V y:ℝ):powc V (P y-2)=Complex.exp (((log V)*(p₀-2):ℝ):ℂ)*phase y (log V):=by
  unfold powc P phase freq;rw [←Complex.exp_add];congr 1;push_cast;ring

theorem actual_mark (j:ℕ){V:ℝ}(v:0<V): -(∫y,weightQ 0 j V y)=Hahn.coeffLog (basis 0 j) V:=by
  have E (y:ℝ):weightQ 0 j V y=Complex.exp ((log V*(p₀-2):ℝ):ℂ)*
      (phase y (log V)*pair (2+p₀) (2-p₀) y*pair (2+p₀) ((2+j)-p₀) y):=by
    unfold weightQ outer;rw [powPhase,show (2:ℝ)-p₀=b₀ by norm_num,show 2+(j:ℝ)-p₀=b₀+j by dsimp [p₀,b₀];ring];simp;ring
  simp_rw [E];rw [integral_const_mul]
  change -(Complex.exp _*mixedWave (2+p₀) (2-p₀) ((2+j)-p₀) (log V))=_
  have S:=mix_shift (a:=2) (b:=2) (d:=2+j) (h:=p₀) (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by have u:=Nat.cast_nonneg (α:=ℝ) j;dsimp [p₀];linarith) (log V)
  rw [S,←mul_assoc,←Complex.exp_add,wave_mark]
  have norm:Complex.exp (((log V*(p₀-2):ℝ):ℂ)+((-p₀*log V:ℝ):ℂ))=(V:ℂ)⁻¹^2:=by
    rw [show (((log V*(p₀-2):ℝ):ℂ)+((-p₀*log V:ℝ):ℂ))= -((log V:ℂ)+(log V:ℂ)) by push_cast;ring,
      Complex.exp_neg,Complex.exp_add,←Complex.ofReal_exp,exp_log v,mul_inv_rev,pow_two]
  rw [norm];simp only [Hahn.coeffLog,basis,rise,one_mul];ring

theorem basis_match (n j:ℕ){V:ℝ}(v:0<V):
    Tendsto (normalized (basis n j) V) (𝓝[>] 0) (𝓝 (Hahn.coeffLog (basis n j) V)):=by
  have H:=line_limit n j v
  cases n with
  | zero=>simpa only [if_true,mul_one,actual_mark j v] using H
  | succ n=>simpa [Hahn.coeffLog,basis,rise_zero] using H

#print axioms basis_match
end AdS5CFT4.SUSY.Lightcone
