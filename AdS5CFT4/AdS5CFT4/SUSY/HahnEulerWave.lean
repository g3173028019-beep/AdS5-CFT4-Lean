import AdS5CFT4.SUSY.HahnGaussMoments

/-! # Euler average equals the convergent, normalized collinear Gauss block
Termwise integration is justified by a summable series of the exact
integrated norms of the Taylor terms, not a formal beta-integral expansion.
-/
open Real MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open PositiveBlock BetaContour

def eu (h:ℕ)(z x:ℝ):=density h h x/(1-z*sigmoid x)^h
def summand (k m:ℕ)(z x:ℝ):=bin k m*z^m*density (k+1+m) (k+1) x

theorem summand_pos (k m:ℕ){z:ℝ}(h:0≤z)(x:ℝ):0≤summand k m z x:=by
  unfold summand bin;positivity [density_pos (k+1+m) (k+1) x]
theorem summand_i (k m:ℕ)(z:ℝ):Integrable (summand k m z):=
  (density_int (i:=k+1+m) (j:=k+1) (by omega) (by omega)).const_mul _
theorem summand_mass (k m:ℕ)(z:ℝ):∫x,summand k m z x=mass (k+1) (k+1)*(z^m*coeff (k+1:ℝ) m):=by
  unfold summand;rw [integral_const_mul,density_mass (by omega) (by omega),←mul_assoc]
  linear_combination z^m*coefficient k m

theorem eu_series (k:ℕ){z:ℝ}(Z:0≤z)(D:z<1)(x:ℝ):
    HasSum (fun m↦summand k m z x) (eu (k+1) z x):=by
  have X:‖z*sigmoid x‖<1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg Z (sigmoid_nonneg x))]
    exact lt_of_le_of_lt (mul_le_of_le_one_right Z (sigmoid_le_one x)) D
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one k X).mul_left (density (k+1) (k+1) x)
  unfold eu;rw [div_eq_mul_one_div]
  apply H.congr_fun;intro m;unfold summand bin density;rw [mul_pow,pow_add];ring

theorem eu_int (k:ℕ){z:ℝ}(Z:0≤z)(D:z<1):
    (∫x,eu (k+1) z x)=mass (k+1) (k+1)*series (k+1:ℝ) z:=by
  have H:=(real_sum (h:=(k:ℝ)+1) (by positivity) Z D).mul_left (mass (k+1) (k+1))
  have I:Summable (fun m:ℕ↦∫x,‖summand k m z x‖):=by
    apply H.summable.congr;intro m
    simp only [Real.norm_eq_abs,abs_of_nonneg (summand_pos k m Z _),summand_mass]
  have J:=hasSum_integral_of_summable_integral_norm (fun m↦summand_i k m z) I
  simp_rw [(eu_series k Z D _).tsum_eq,summand_mass] at J
  exact J.unique H

theorem sigmoid_shift (v x:ℝ):
    sigmoid (x+v)=exp v*sigmoid x/(1-(1-exp v)*sigmoid x):=by
  have p:=exp_pos (-x);have q:=exp_pos v
  have S:sigmoid x=1/(1+exp (-x)):=by simp [sigmoid_def,one_div]
  have E:sigmoid (x+v)=exp v/(exp v+exp (-x)):=by
    rw [sigmoid_def,neg_add,exp_add,exp_neg v]
    field_simp [q.ne',(add_pos q p).ne',(by positivity:1+exp (-x)*(exp v)⁻¹≠0)] <;> ring
  have D:1-(1-exp v)*sigmoid x=(exp v+exp (-x))/(1+exp (-x)):=by
    rw [S];field_simp [(by positivity:1+exp (-x)≠0)] <;> ring
  rw [E,D,S];field_simp [(add_pos q p).ne',(by positivity:1+exp (-x)≠0)]

theorem glu_euler (n:ℕ)(v:ℝ):
    glu n n v=((exp v^n*(∫x,eu (n+n) (1-exp v) x):ℝ):ℂ):=by
  have H (x:ℝ):profile n n x*profile n n (x+v)=((exp v^n*eu (n+n) (1-exp v) x:ℝ):ℂ):=by
    rw [nat_profile,nat_profile,←Complex.ofReal_mul];congr 1;unfold eu density
    have P:0<1-(1-exp v)*sigmoid x:=by
      have s:=sigmoid_lt_one x;have t:=mul_pos (exp_pos v) (sigmoid_pos x);linarith
    have T:1-sigmoid (x+v)=(1-sigmoid x)/(1-(1-exp v)*sigmoid x):=by
      let d:=1-(1-exp v)*sigmoid x
      have dn:d≠0:=P.ne'
      rw [sigmoid_shift];change 1-exp v*sigmoid x/d=(1-sigmoid x)/d
      apply (eq_div_iff dn).mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ dn];unfold d;ring
    rw [T,sigmoid_shift];simp only [mul_pow,div_pow,pow_add]
    field_simp [P.ne']
  unfold glu;simp_rw [H];rw [←integral_const_mul]
  exact integral_ofReal

theorem gauss_wave (n k:ℕ)(N:n+n=k+1)(I:0<n){V:ℝ}(v0:0<V)(v1:V≤1):
    wave n n (log V)=(V:ℂ)^n*wave n n 0*(series (k+1:ℝ) (1-V):ℝ):=by
  have nn:0<(n:ℝ):=by exact_mod_cast I
  rw [glued nn nn,glu_euler,exp_log v0,N,eu_int k (sub_nonneg.mpr v1) (by linarith),origin nn]
  unfold mass;push_cast
  have Q:(k:ℝ)+1=(n:ℝ)+n:=by exact_mod_cast N.symm
  rw [Q];ring

#print axioms gauss_wave
end AdS5CFT4.SUSY.Hahn
