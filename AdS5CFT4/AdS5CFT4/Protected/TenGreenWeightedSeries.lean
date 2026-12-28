import AdS5CFT4.Moduli.D3GreenExpansion

/-! The powers of the summation index needed to resolve the genuine
ten-dimensional Green function into S⁵ harmonic layers. All series
are absolutely convergent inside the radial unit disk, including the
two weighted sums; no formal interchange of derivatives and infinite
sums is needed. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen
open Complex Finset
open AdS5CFT4.Moduli.Multipoles
def indexPow (m:ℕ)(z:ℂ)(n:ℕ):ℂ:=((n:ℂ)+1)^m*z^n
lemma choose2 (n:ℕ):2*((n+2).choose 2:ℂ)=((n:ℂ)+1)*((n:ℂ)+2):=by
  have H:=Nat.ascFactorial_eq_factorial_mul_choose n 2
  simp [Nat.ascFactorial_succ,Nat.ascFactorial_zero] at H
  have C := congrArg (fun x:ℕ => (x:ℂ)) H.symm
  push_cast at C
  linear_combination C
lemma choose3 (n:ℕ):6*((n+3).choose 3:ℂ)=((n:ℂ)+1)*((n:ℂ)+2)*((n:ℂ)+3):=by
  have H:=Nat.ascFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at H
  have C := congrArg (fun x:ℕ => (x:ℂ)) H.symm
  push_cast at C
  linear_combination C
lemma pointwise_two (z:ℂ)(n:ℕ):indexPow 2 z n=
  2*(((n+2).choose 2:ℂ)*z^n)-indexPow 1 z n:=by
  unfold indexPow; rw [pow_one]; linear_combination -z^n*choose2 n
lemma pointwise_three (z:ℂ)(n:ℕ):indexPow 3 z n=
  6*(((n+3).choose 3:ℂ)*z^n)-6*(((n+2).choose 2:ℂ)*z^n)+indexPow 1 z n:=by
  unfold indexPow; rw [pow_one]; linear_combination -z^n*choose3 n+3*z^n*choose2 n
theorem has_one {z:ℂ}(hz:‖z‖<1):HasSum (indexPow 1 z) (1/(1-z)^2):=by
  convert double_sum hz using 1
  funext n; simp [indexPow,seq2]
theorem has_two {z:ℂ}(hz:‖z‖<1):HasSum (indexPow 2 z) ((1+z)/(1-z)^3):=by
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left 2
  have Q:=H.sub (has_one hz)
  have nz:1-z≠0:=by
    intro e;have E:z=1:=by linear_combination -e
    subst z;simp at hz
  convert Q using 1
  · funext n; exact pointwise_two z n
  · field_simp [nz];ring
theorem has_three {z:ℂ}(hz:‖z‖<1):HasSum (indexPow 3 z) ((1+4*z+z^2)/(1-z)^4):=by
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 3 hz).mul_left 6
  have J:=(hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left 6
  have Q:=(H.sub J).add (has_one hz)
  have nz:1-z≠0:=by
    intro e;have E:z=1:=by linear_combination -e
    subst z;simp at hz
  convert Q using 1
  · funext n;exact pointwise_three z n
  · field_simp [nz];ring
lemma abs_index (m:ℕ) {z:ℂ} (hz:‖z‖<1) (H:∀{w:ℂ},‖w‖<1→Summable (indexPow m w)):
    Summable fun n↦‖indexPow m z n‖:=by
  have A:=H (w:=(‖z‖:ℂ)) (by simpa using hz)
  have B:Summable (fun n:ℕ => (indexPow m (‖z‖:ℂ) n).re):=(Complex.reCLM.hasSum A.hasSum).summable
  have E(n:ℕ):‖indexPow m z n‖=(indexPow m (‖z‖:ℂ) n).re:=by
    have N:‖(n:ℂ)+1‖=(n:ℝ)+1:=by
      rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast];norm_cast
    unfold indexPow
    rw [norm_mul,norm_pow,norm_pow,N]
    simp only [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  simpa only [←E] using B
def convolution (a b:ℕ→ℂ) (n:ℕ):ℂ:=∑ij∈Finset.antidiagonal n,a ij.1*b ij.2
theorem cauchy {a b:ℕ→ℂ}{A B:ℂ}(ha:HasSum a A)(hb:HasSum b B)
   (aa:Summable fun n↦‖a n‖)(ab:Summable fun n↦‖b n‖):
   HasSum (convolution a b) (A*B):=by
  have H:=(summable_norm_sum_mul_antidiagonal_of_summable_norm aa ab).of_norm.hasSum
  rw [←tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm aa ab,ha.tsum_eq,hb.tsum_eq] at H
  exact H
#print axioms has_three
#print axioms abs_index
#print axioms cauchy
end AdS5CFT4.Protected.TenGreen
