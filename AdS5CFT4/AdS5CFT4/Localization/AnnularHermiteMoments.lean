import AdS5CFT4.Localization.JointHermiteOneMoment
/-! # Actual oscillator matrix entries for scaled polynomial moments
The real finite-rank Gaussian measure is the S4 Hermitian convention.
Use the measured normalized Hermite basis, not a holomorphic trace Gram.
Multiplication by the scaled Cartan variable is a two-neighbour Jacobi
operator with its true square-root ladder coefficients. -/
noncomputable section
open MeasureTheory Finset Real Polynomial
namespace AdS5CFT4.Localization.Annular
open JointHermite WilsonMultiplicative

def entry(N p i j:ℕ):ℝ:=∫x:ℝ,(scale N*x)^p*JointHermite.orbital i x*JointHermite.orbital j x ∂stdGaussian

theorem entry_integrable(N p i j:ℕ):
    Integrable (fun x:ℝ↦(scale N*x)^p*JointHermite.orbital i x*JointHermite.orbital j x) stdGaussian:=by
  let c:ℝ:=(scale N)^p/(sqrt (i.factorial:ℝ)*sqrt (j.factorial:ℝ))
  have H:=integrable_gaussianPoly (X^p*hermiteR i*hermiteR j) 0
  apply (H.const_mul c).congr
  filter_upwards with x
  unfold c JointHermite.orbital hfun
  simp only [eval_mul,eval_pow,eval_X,zero_mul,Real.exp_zero,mul_one,smul_eq_mul,mul_pow]
  ring

theorem entry_symm(N p i j:ℕ):entry N p i j=entry N p j i:=by
  unfold entry
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem entry_zero(N i j:ℕ):entry N 0 i j=if i=j then 1 else 0:=by
  unfold entry JointHermite.orbital hfun
  have H:(∫x:ℝ,(scale N*x)^0*((hermiteR i).eval x/sqrt (i.factorial:ℝ))*
      ((hermiteR j).eval x/sqrt (j.factorial:ℝ)) ∂stdGaussian)=
      hermiteGram i j 0/(sqrt (i.factorial:ℝ)*sqrt (j.factorial:ℝ)):=by
    unfold hermiteGram gaussianPoly
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards with x
    simp only [eval_mul,pow_zero,one_mul,zero_mul,Real.exp_zero,mul_one,div_mul_div_comm]
  rw [H,hermiteGram_zero_source]
  by_cases Q:i=j
  · subst j
    rw [if_pos rfl,if_pos rfl,←sq,sq_sqrt (by positivity)]
    exact div_self (by positivity)
  · rw [if_neg Q,if_neg Q,zero_div]

theorem orbital_ladder(i:ℕ)(x:ℝ):
    x*JointHermite.orbital i x=sqrt ((i:ℝ)+1)*JointHermite.orbital (i+1) x+sqrt (i:ℝ)*JointHermite.orbital (i-1) x:=by
  cases i with
  | zero =>
    simp only [JointHermite.orbital,Nat.cast_zero,zero_add,sqrt_one,one_mul,sqrt_zero,zero_mul,add_zero,Nat.zero_sub,
      Nat.zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,hfun,hermiteR_zero,eval_one,mul_one]
    rw [show hermiteR 1=hermiteR (0+1) by rfl,hermiteR_raise 0,hermiteR_zero]
    simp
  | succ i =>
    have H:x*hfun (i+1) x=hfun (i+2) x+((i:ℝ)+1)*hfun i x:=by
      simp only [hfun]
      rw [hermiteR_raise (i+1),hermiteR_lower i]
      simp [hfun]
    have J(k:ℕ):sqrt ((k+1).factorial:ℝ)=sqrt ((k:ℝ)+1)*sqrt (k.factorial:ℝ):=by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.sqrt_mul (by positivity)]
    unfold JointHermite.orbital
    rw [←mul_div_assoc,H,show i+1-1=i by omega]
    push_cast
    rw [J (i+1),J i]
    push_cast
    have A:0<sqrt ((i:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
    have B:0<sqrt ((i:ℝ)+1+1):=Real.sqrt_pos.mpr (by positivity)
    have D:0<sqrt (i.factorial:ℝ):=Real.sqrt_pos.mpr (by positivity)
    have E:(sqrt ((i:ℝ)+1))^2=(i:ℝ)+1:=Real.sq_sqrt (by positivity)
    field_simp [A.ne',B.ne',D.ne']
    rw [E]
    ring

def up(N i:ℕ):ℝ:=scale N*sqrt ((i:ℝ)+1)
def down(N i:ℕ):ℝ:=scale N*sqrt (i:ℝ)

theorem recurrence(N p i j:ℕ):
    entry N (p+1) i j=up N i*entry N p (i+1) j+down N i*entry N p (i-1) j:=by
  have E(x:ℝ):(scale N*x)^(p+1)*JointHermite.orbital i x*JointHermite.orbital j x=
      up N i*((scale N*x)^p*JointHermite.orbital (i+1) x*JointHermite.orbital j x)+
      down N i*((scale N*x)^p*JointHermite.orbital (i-1) x*JointHermite.orbital j x):=by
    unfold up down
    rw [pow_succ,show (scale N*x)^p*(scale N*x)*JointHermite.orbital i x*JointHermite.orbital j x=
      (scale N*x)^p*scale N*(x*JointHermite.orbital i x)*JointHermite.orbital j x by ring,orbital_ladder]
    ring
  unfold entry
  simp_rw [E]
  rw [integral_add ((entry_integrable N p (i+1) j).const_mul _) ((entry_integrable N p (i-1) j).const_mul _),
    integral_const_mul,integral_const_mul]

theorem entry_band(N p i j:ℕ)(H:i+p < j ∨ j+p < i):entry N p i j=0:=by
  induction p generalizing i j with
  | zero => rw [entry_zero,if_neg (by omega)]
  | succ p ih=>
    rw [recurrence,ih (i:=i+1) (j:=j) (by omega),mul_zero,zero_add]
    by_cases I:i=0
    · subst i;simp [down]
    · rw [ih (i:=i-1) (j:=j) (by omega),mul_zero]

theorem finite_composition(N p q i k L:ℕ)(H:i+p < L):
    entry N (p+q) i k=∑j∈range L,entry N p i j*entry N q j k:=by
  induction p generalizing i with
  | zero =>
    rw [zero_add]
    simp only [entry_zero,ite_mul,one_mul,zero_mul]
    simp [mem_range.mp (show i∈range L by simpa using H)]
  | succ p ih =>
    rw [show p+1+q=p+q+1 by omega,recurrence,ih (i+1) (by omega),ih (i-1) (by omega)]
    simp_rw [recurrence N p,add_mul,mul_assoc,sum_add_distrib]
    rw [←mul_sum,←mul_sum]

#print axioms entry_zero
#print axioms recurrence
#print axioms entry_band
#print axioms finite_composition
end AdS5CFT4.Localization.Annular
