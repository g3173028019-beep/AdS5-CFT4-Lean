import AdS5CFT4.Localization.DefectBootstrapUniformGauss
/-! Positive coefficient likelihood ratio for the real long-defect
hypergeometric function of arXiv:2203.09556 Eq.(2.28). The rank-dependent
recurrence is taken from the actual Pochhammer coefficients, not a fitted
large-dimension approximation. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.DefectBootstrap

def rate(Δ:ℝ)(k:ℕ):ℝ:=(Δ+1+k)*(Δ+2+k)/(((k:ℝ)+1)*(2*Δ+4+k))

lemma rate_pos{Δ:ℝ}(D:1<Δ)(k:ℕ):0<rate Δ k:=by
  unfold rate
  positivity

lemma rate_step{Δ:ℝ}(D:1<Δ)(k:ℕ):hc Δ (k+1)=rate Δ k*hc Δ k:=by
  unfold rate
  have E:=hc_step D k
  field_simp [show (k:ℝ)+1≠0 by positivity,show 2*Δ+4+k≠0 by positivity]
  linear_combination E

lemma rate_strict{a b:ℝ}(A:1<a)(B:a<b)(k:ℕ):rate a k<rate b k:=by
  have C:1<b:=A.trans B
  have U:0<((k:ℝ)+1)*(2*a+4+k):=by positivity
  have V:0<((k:ℝ)+1)*(2*b+4+k):=by positivity
  have E:
      (b+1+k)*(b+2+k)*(((k:ℝ)+1)*(2*a+4+k))-
      (a+1+k)*(a+2+k)*(((k:ℝ)+1)*(2*b+4+k))=
      ((k:ℝ)+1)*(b-a)*((a+1+k)*(2*a+5)+(a+3)+(b-a)*(2*a+4+k)):=by ring
  have P:0<((k:ℝ)+1)*(b-a)*((a+1+k)*(2*a+5)+(a+3)+(b-a)*(2*a+4+k)):=by positivity
  unfold rate
  apply (div_lt_div_iff₀ U V).2
  linarith only [E,P]

def coeffRatio(a b:ℝ)(k:ℕ):ℝ:=hc b k/hc a k

lemma coeff_ratio_step{a b:ℝ}(A:1<a)(B:a<b)(k:ℕ):
    coeffRatio a b k < coeffRatio a b (k+1):=by
  have C:=A.trans B
  have P:=rate_pos A k
  have Q:=rate_pos C k
  have X:=coeff_pos A k
  have Y:=coeff_pos C k
  unfold coeffRatio
  rw [rate_step A,rate_step C]
  apply (div_lt_div_iff₀ X (mul_pos P X)).2
  have E:=mul_lt_mul_of_pos_right (rate_strict A B k) (mul_pos X Y)
  nlinarith only [E]

lemma coeff_ratio_mono{a b:ℝ}(A:1<a)(B:a<b):Monotone (coeffRatio a b):=
  (strictMono_nat_of_lt_succ (coeff_ratio_step A B)).monotone

theorem coefficient_order{a b:ℝ}(A:1<a)(B:a<b){i j:ℕ}(J : j ≤ i):
    hc b j*hc a i ≤ hc b i*hc a j:=by
  have H:=coeff_ratio_mono A B J
  unfold coeffRatio at H
  exact (div_le_div_iff₀ (coeff_pos A j) (coeff_pos A i)).1 H

#print axioms rate_strict
#print axioms coefficient_order
end AdS5CFT4.Localization.DefectBootstrap
