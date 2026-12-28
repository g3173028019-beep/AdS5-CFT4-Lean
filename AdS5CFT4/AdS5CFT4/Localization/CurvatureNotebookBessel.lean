import AdS5CFT4.Localization.CurvatureContourBessel
/-! Actual tilted Bessel in the original notebook, whose iθ(n)
strips g^n before any TS coefficient is formed. We use the
genuine I_n power series with the positive real square-root
factor. This gives the exact source normalization, including
the g-dependent argument, rather than a guessed small-g matrix. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.WilsonZeros
open AdS5CFT4.Localization.DefectBPS

def D(φ:ℝ):ℝ:=π^2-φ^2
def arg(g φ:ℝ):ℝ:=4*g^2*D φ
def factor(n:ℕ)(φ:ℝ):ℝ:=((2:ℝ)^n/2)*((π+φ)^n-(-1:ℝ)^n*(π-φ)^n)
def normalized(n:ℕ)(g φ:ℝ):ℝ:=factor n φ*shiftBessel n (arg g φ)
def bessel(n:ℕ)(z:ℝ):ℝ:=(z/2)^n*shiftBessel n (z^2/4)
def sourceI(n:ℕ)(g φ:ℝ):ℝ:=
  bessel n (4*g*Real.sqrt (D φ))/2*
    ((Real.sqrt ((π+φ)/(π-φ)))^n-(-1:ℝ)^n*(Real.sqrt ((π-φ)/(π+φ)))^n)

lemma D_pos {φ:ℝ}(H:|φ|<π):0<D φ:=by
  unfold D
  have B:=abs_lt.mp H
  nlinarith [mul_pos (by linarith :0<π+φ) (by linarith :0<π-φ)]
lemma actual_tilted_Bessel(n:ℕ)(g φ:ℝ)(H:|φ|<π):
    sourceI n g φ=g^n*normalized n g φ:=by
  have L:=abs_lt.mp H
  have A:0<π+φ:=by linarith [L.1]
  have B:0<π-φ:=by linarith [L.2]
  have Q:D φ=(π+φ)*(π-φ):=by unfold D;ring
  have S:Real.sqrt (D φ)*Real.sqrt ((π+φ)/(π-φ))=π+φ:=by
    rw [←Real.sqrt_mul (D_pos H).le,Q]
    have E:(π+φ)*(π-φ)*((π+φ)/(π-φ))=(π+φ)^2:=by field_simp [B.ne']
    rw [E,Real.sqrt_sq_eq_abs,abs_of_pos A]
  have T:Real.sqrt (D φ)*Real.sqrt ((π-φ)/(π+φ))=π-φ:=by
    rw [←Real.sqrt_mul (D_pos H).le,Q]
    have E:(π+φ)*(π-φ)*((π-φ)/(π+φ))=(π-φ)^2:=by field_simp [A.ne']
    rw [E,Real.sqrt_sq_eq_abs,abs_of_pos B]
  have E:(4*g*Real.sqrt (D φ))^2/4=arg g φ:=by
    unfold arg
    rw [mul_pow,Real.sq_sqrt (D_pos H).le]
    ring
  unfold sourceI bessel normalized factor
  rw [E,show 4*g*Real.sqrt (D φ)/2=2*g*Real.sqrt (D φ) by ring,mul_pow,mul_pow]
  have S':(Real.sqrt (D φ))^n*(Real.sqrt ((π+φ)/(π-φ)))^n=(π+φ)^n:=by rw [←mul_pow,S]
  have T':(Real.sqrt (D φ))^n*(Real.sqrt ((π-φ)/(π+φ)))^n=(π-φ)^n:=by rw [←mul_pow,T]
  calc
    _=g^n*(2^n/2*((Real.sqrt (D φ))^n*(Real.sqrt ((π+φ)/(π-φ)))^n-
      (-1)^n*((Real.sqrt (D φ))^n*(Real.sqrt ((π-φ)/(π+φ)))^n))*shiftBessel n (arg g φ)):=by ring
    _=_:=by rw [S',T']


lemma norm_cont(n:ℕ)(φ:ℝ):Continuous (fun g=>normalized n g φ):=by
  unfold normalized
  exact continuous_const.mul ((shift_cont n).comp (by unfold arg;fun_prop))
lemma normalization1(g φ:ℝ):normalized 1 g φ=2*π*shiftBessel 1 (arg g φ):=by
  unfold normalized factor
  norm_num
  ring_nf
  simp
lemma normalization2(g φ:ℝ):normalized 2 g φ=8*π*φ*shiftBessel 2 (arg g φ):=by
  unfold normalized factor
  norm_num
  ring_nf
  simp
lemma normalization3(g φ:ℝ):
    normalized 3 g φ=(8*π^3+24*π*φ^2)*shiftBessel 3 (arg g φ):=by
  unfold normalized factor
  norm_num
  ring_nf
  simp
lemma norm1_pos(g φ:ℝ)(H:|φ|<π):0<normalized 1 g φ:=by
  rw [normalization1]
  exact mul_pos (by positivity) (shift_positive 1 (by unfold arg;positivity [D_pos H]))
lemma norm1_zero(φ:ℝ):normalized 1 0 φ=2*π:=by norm_num [normalization1,arg,shift_at_zero]
lemma norm2_ratio_zero(φ:ℝ):normalized 2 0 φ/normalized 1 0 φ=2*φ:=by
  rw [norm1_zero,normalization2]
  norm_num [arg,shift_at_zero]
  field_simp [Real.pi_ne_zero]
  ring
lemma norm3_ratio_zero(φ:ℝ):normalized 3 0 φ/normalized 1 0 φ=(2/3)*π^2+2*φ^2:=by
  rw [norm1_zero,normalization3]
  norm_num [arg,shift_at_zero]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms actual_tilted_Bessel
#print axioms norm2_ratio_zero
#print axioms norm3_ratio_zero
end AdS5CFT4.Localization.CurvatureNotebookBessel
