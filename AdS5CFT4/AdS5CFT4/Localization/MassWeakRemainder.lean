import AdS5CFT4.Localization.MassWeakTaylor
/-! At every real x, the actual J kernel admits finite weak-order
Taylor remainders bounded by the next even power with a finite
rank-independent constant. No convergence for |x|≥1 is asserted. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel

theorem shape_split(r:ℝ)(R0:0≤r):
    (1-r)/(1+r)^4=2*invPow 3 r-invPow 2 r:=by
  unfold invPow
  field_simp [show 1+r≠0 by positivity] <;>ring

theorem choose_split(k:ℕ):
    A k=3*(2*((k+3).choose 3:ℝ)-((k+2).choose 2:ℝ)):=by
  have E:=Nat.choose_succ_succ (k+2) 2
  have H:((k+3).choose 3:ℝ)=((k+2).choose 2:ℝ)+((k+2).choose 3:ℝ):=by exact_mod_cast E
  unfold A c d
  linarith

theorem poly_split(n:ℕ)(r:ℝ):
    (∑k∈range (n+1),A k*(-r)^k)=3*(2*polyTaylor 3 n r-polyTaylor 2 n r):=by
  unfold polyTaylor
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [choose_split,show 3+k=k+3 by omega,show 2+k=k+2 by omega,
    show -r=(-1:ℝ)*r by ring,mul_pow]
  ring

def errorC(n:ℕ):ℝ:=3*(2*((n+4).choose 3:ℝ)+((n+3).choose 2:ℝ))
theorem errorC_nonneg(n:ℕ):0≤errorC n:=by unfold errorC;positivity

theorem shape_error(n:ℕ){r:ℝ}(R0:0≤r):
    |3*(1-r)/(1+r)^4-(∑k∈range (n+1),A k*(-r)^k)|≤errorC n*r^(n+1):=by
  rw [show 3*(1-r)/(1+r)^4=3*((1-r)/(1+r)^4) by ring,shape_split r R0,poly_split]
  rw [show 3*(2*invPow 3 r-invPow 2 r)-3*(2*polyTaylor 3 n r-polyTaylor 2 n r)=
    3*(2*(invPow 3 r-polyTaylor 3 n r)-(invPow 2 r-polyTaylor 2 n r)) by ring,abs_mul,abs_of_pos (by norm_num:0<(3:ℝ))]
  calc
    _≤3*(|2*(invPow 3 r-polyTaylor 3 n r)|+|invPow 2 r-polyTaylor 2 n r|):=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num:0≤(3:ℝ))
    _≤3*(2*((3+n+1).choose 3:ℝ)*r^(n+1)+((2+n+1).choose 2:ℝ)*r^(n+1)):=by
      rw [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(3:ℝ))
      rw [mul_assoc (2:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left (taylor_error 3 n R0) (by norm_num:0≤(2:ℝ))) (taylor_error 2 n R0)
    _=_:=by unfold errorC;rw [show 3+n+1=n+4 by omega,show 2+n+1=n+3 by omega];ring

theorem coeff_rescale(j k:ℕ)(x:ℝ):
    coeff j k x=(x^2/(p j)^2/p j)*(A k*(-(x^2/(p j)^2))^k):=by
  unfold coeff
  rw [show -(x^2/(p j)^2)=(-1:ℝ)*(x^2/(p j)^2) by ring,mul_pow,div_pow,←pow_mul,←pow_mul]
  rw [show 2*(k+1)=2*k+2 by omega,show 2*k+3=2*k+2+1 by omega,pow_add,pow_succ,pow_add]
  field_simp [(p_pos j).ne'] <;>ring

theorem term_error(n j:ℕ)(x:ℝ):
    |term j x-(∑k∈range (n+1),coeff j k x)|≤errorC n*x^(2*(n+2))/(p j)^(2*n+5):=by
  let z:=x^2/(p j)^2
  have Z0:0≤z:=by unfold z;positivity
  have P:=p_pos j
  have T:term j x=(z/p j)*(3*(1-z)/(1+z)^4):=by unfold term z;field_simp [P.ne'] <;>ring
  rw [T]
  simp_rw [coeff_rescale]
  change |z/p j*(3*(1-z)/(1+z)^4)-(∑k∈range (n+1),z/p j*(A k*(-z)^k))|≤_
  rw [←mul_sum,←mul_sub,abs_mul,abs_of_nonneg (div_nonneg Z0 P.le)]
  calc
    _≤(z/p j)*(errorC n*z^(n+1)):=mul_le_mul_of_nonneg_left (shape_error n Z0) (div_nonneg Z0 P.le)
    _=_:=by
      unfold z
      rw [div_pow,←pow_mul,←pow_mul,show 2*(n+2)=2*(n+1)+2 by omega,show 2*n+5=2*(n+1)+2+1 by omega,pow_add,pow_succ,pow_add]
      field_simp [P.ne'] <;>ring

theorem finite_terms_sum(n:ℕ)(x:ℝ):
    HasSum (fun j↦∑k∈range (n+1),coeff j k x) (∑k∈range (n+1),seriesTerm k x):=by
  have H(k:ℕ):HasSum (fun j↦coeff j k x) (seriesTerm k x):=by
    have S:Summable (fun j↦coeff j k x):=by
      unfold coeff
      simpa [div_eq_mul_inv] using (sum_moment (show 1<2*k+3 by omega)).mul_left ((-1:ℝ)^k*A k*x^(2*(k+1)))
    exact (row_sum k x) ▸ S.hasSum
  induction n with
  | zero=>simpa using H 0
  | succ n IH=>
      have E: (fun j:ℕ↦∑k∈range (n+1+1),coeff j k x)=(fun j:ℕ↦(∑k∈range (n+1),coeff j k x)+coeff j (n+1) x):=by funext j;rw [sum_range_succ]
      rw [E,sum_range_succ]
      exact IH.add (H (n+1))
theorem J_error(n:ℕ)(x:ℝ):
    |J x-(∑k∈range (n+1),seriesTerm k x)|≤errorC n*x^(2*(n+2))*MassKernel.moment (2*n+5):=by
  have H:HasSum (fun j↦term j x-(∑k∈range (n+1),coeff j k x)) (J x-(∑k∈range (n+1),seriesTerm k x)):=
    (as_sum x).sub (finite_terms_sum n x)
  have B:Summable (fun j:ℕ↦errorC n*x^(2*(n+2))*(1/(p j)^(2*n+5))):=
    (sum_moment (show 1<2*n+5 by omega)).mul_left _
  have U:Summable (fun j↦|term j x-(∑k∈range (n+1),coeff j k x)|):=
    B.of_nonneg_of_le (fun _↦abs_nonneg _) (fun j↦(term_error n j x).trans_eq (by ring))
  have I:=norm_tsum_le_tsum_norm (f:=fun j↦term j x-(∑k∈range (n+1),coeff j k x))
    (by simpa only [Real.norm_eq_abs] using U)
  rw [Real.norm_eq_abs,H.tsum_eq] at I
  simp only [Real.norm_eq_abs] at I
  apply I.trans
  calc
    _≤∑' j,errorC n*x^(2*(n+2))*(1/(p j)^(2*n+5)):=
      U.tsum_le_tsum (fun j↦(term_error n j x).trans_eq (by ring)) B
    _=_:=by rw [tsum_mul_left];rfl
#print axioms term_error
#print axioms J_error
end AdS5CFT4.Localization.MassWeakSeries
