import AdS5CFT4.Localization.IndexHaarRealBulkDictionary

/-! Actual singlet subtraction in the integral, before taking rank
large: the adjoint character |Tr U^k|²−1 is pointwise distinct from
the U(N) character. Identifying this center-neutral U(N) Weyl integral
with SU(N) Haar uses the usual normalized group-measure decomposition
as a physical/mathematical input, not a new all-gauge-group proof. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Filter MeasureTheory SchurGas
open scoped Topology
noncomputable section

def singletonExponent(c:ℕ→ℝ):ℝ:=∑'i,c i/((i+1:ℕ):ℝ)
def adjointExponent {N:ℕ}(c:ℕ→ℝ)(x:Fin N→ℝ):ℝ:=
     ∑'i,c i*(traceSquare i x-1)/((i+1:ℕ):ℝ)
def centerSubtractedIndex(N:ℕ)(c:ℕ→ℝ):ℝ:=
    ∫x,realDensity x*Real.exp (adjointExponent c x) ∂angles N

theorem singleton_summable(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)):
    Summable (fun i=>c i/((i+1:ℕ):ℝ)):=by
  apply H.of_norm_bounded
  intro i
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ ((i+1:ℕ):ℝ))]
  exact div_le_self (abs_nonneg _) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i])

theorem adjoint_exp_eq {N:ℕ}(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(x:Fin N→ℝ):
    adjointExponent c x=fullSource c x-singletonExponent c:=by
  unfold adjointExponent fullSource singletonExponent
  rw [←(source_summable c H x).tsum_sub (singleton_summable c H)]
  apply tsum_congr;intro i
  unfold source normalizedWinding
  ring

theorem exact_center_subtraction(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)):
    centerSubtractedIndex N c=Real.exp (-singletonExponent c)*fullIndex N c:=by
  unfold centerSubtractedIndex fullIndex
  simp_rw [adjoint_exp_eq c H,sub_eq_add_neg,Real.exp_add]
  rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x;ring

theorem center_index_integrable(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)):
    Integrable (fun x:Fin N→ℝ=>realDensity x*Real.exp (adjointExponent c x)) (angles N):=by
  apply ((whole_i N c H).mul_const (Real.exp (-singletonExponent c))).congr
  filter_upwards with x
  rw [adjoint_exp_eq c H,sub_eq_add_neg,Real.exp_add]
  ring

def gravTerm(p q:ℂ)(Y:Fin 3→ℂ)(n:ℕ):ℂ:=
    KKIndex.graviton (p^(n+1)) (q^(n+1)) (KKIndex.windY Y n)/((n:ℂ)+1)

theorem grav_term_difference {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)(Bal:Y 0*Y 1*Y 2=p*q)
    (n:ℕ)(R:KKIndex.denom (KKIndex.windY (complexY Y) n)≠0):
    gravTerm p q (complexY Y) n=KKIndex.fockTerm p q (complexY Y) n-
      ((realLetter p q Y n/((n+1:ℕ):ℝ):ℝ):ℂ):=by
  have PN:‖(p:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos P.1] using P.2
  have QN:‖(q:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos Q.1] using Q.2
  have YN(i:Fin 3):‖complexY Y i‖<1:=by simpa [complexY,Real.norm_eq_abs,abs_of_pos (H i).1] using (H i).2
  have B:KKIndex.e3 (complexY Y)=(p:ℂ)*(q:ℂ):=by
    unfold KKIndex.e3 complexY;exact_mod_cast Bal
  have F:=KKIndex.tower_fock_term PN QN YN B n R
  unfold gravTerm
  push_cast
  rw [realLetter_matches P Q Bal n,←F]
  ring

theorem real_KK_no_singleton_limit {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1)(Bal:Y 0*Y 1*Y 2=p*q)
    (R:∀n,KKIndex.denom (KKIndex.windY (complexY Y) n)≠0):
    Tendsto (fun N:ℕ=>(centerSubtractedIndex N (realLetter p q Y):ℂ)) atTop
      (𝓝 (Complex.exp (∑'n:ℕ,gravTerm p q (complexY Y) n))):=by
  let c:=realLetter p q Y
  have HC:=letter_summable P Q H P0 Q1
  have SS:=singleton_summable c HC
  have PN:‖(p:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos P.1] using P.2
  have QN:‖(q:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos Q.1] using Q.2
  have YN(i:Fin 3):‖complexY Y i‖<1:=by simpa [complexY,Real.norm_eq_abs,abs_of_pos (H i).1] using (H i).2
  have S:=KKIndex.fock_summable PN QN YN
  have SC:Summable (fun n:ℕ=>((c n/((n+1:ℕ):ℝ):ℝ):ℂ)):=Complex.ofRealCLM.summable SS
  have G:(∑'n:ℕ,gravTerm p q (complexY Y) n)=
      (∑'n:ℕ,KKIndex.fockTerm p q (complexY Y) n)-(singletonExponent c:ℂ):=by
    simp_rw [grav_term_difference P Q H Bal _ (R _)]
    rw [S.tsum_sub SC,singletonExponent,Complex.ofReal_tsum]
  rw [G,Complex.exp_sub]
  have TL:=full_real_gauge_bulk_limit P Q H P0 Q1 Bal
  have X:=TL.const_mul ((Real.exp (-singletonExponent c):ℝ):ℂ)
  simp only [Complex.ofReal_exp,Complex.ofReal_neg,Complex.exp_neg] at X
  have E:(fun N:ℕ=>(centerSubtractedIndex N c:ℂ))=
      (fun N:ℕ=>(Complex.exp (-(singletonExponent c:ℂ)))*(fullIndex N c:ℂ)):=by
    funext N;rw [exact_center_subtraction N c HC,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  rw [E,Complex.exp_neg]
  simpa only [div_eq_mul_inv,mul_comm] using X

#print axioms exact_center_subtraction
#print axioms real_KK_no_singleton_limit
end
end AdS5CFT4.Localization.IndexHaarStable
