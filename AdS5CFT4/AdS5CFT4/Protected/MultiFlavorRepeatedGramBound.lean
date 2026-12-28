import AdS5CFT4.Protected.MultiFlavorRepeatedAverage
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*}[Fintype F] {n:ℕ}
def eNormSq(v:P n→ℂ):ℝ:=∑s:P n,‖v s‖^2
def corr(v:P n→ℂ)(q:P n):ℂ:=∑s:P n,conj (v s)*v (q*s)
lemma corr_one(v:P n→ℂ):corr v 1=(eNormSq v:ℂ):=by
 unfold corr eNormSq
 simp only [one_mul,Complex.ofReal_sum,Complex.ofReal_pow]
 apply sum_congr rfl;intro s _
 rw [mul_comm,Complex.mul_conj']
lemma corr_bound(v:P n→ℂ)(q:P n):‖corr v q‖≤eNormSq v:=by
 calc ‖corr v q‖≤∑s:P n,‖v s‖*‖v (q*s)‖:=by
        unfold corr;simpa only [norm_mul,Complex.norm_conj] using norm_sum_le univ (fun s:P n=>conj (v s)*v (q*s))
      _≤∑s:P n,(‖v s‖^2+‖v (q*s)‖^2)/2:=sum_le_sum (fun s _=>by nlinarith [sq_nonneg (‖v s‖-‖v (q*s)‖)])
      _=eNormSq v:=by
        have E : (∑x:P n,‖v (q*x)‖^2)=(∑x:P n,‖v x‖^2) := Equiv.sum_comp (Equiv.mulLeft q) (fun s:P n=>‖v s‖^2)
        rw [←sum_div,sum_add_distrib,E]
        unfold eNormSq;ring
def goodOneEquiv(N n:ℕ):Good N (1:P n)≃Coloring N n where
 toFun u:=u.val
 invFun u:=⟨u,by intro i;rfl⟩
 left_inv u:=Subtype.ext rfl
 right_inv u:=rfl
lemma count_one(N n:ℕ):count N (1:P n)=N^n:=by unfold count;rw [Fintype.card_congr (goodOneEquiv N n)];simp
lemma W_one(N n:ℕ):W N (1:P n)=(N:ℂ)^n:=by unfold W;rw [count_one];norm_cast
lemma qform_corr(N:ℕ)(v:P n→ℂ):qform N v=∑q:P n,W N q*corr v q:=by
 unfold qform G corr
 simp_rw [mul_sum]
 conv_lhs=>rw [sum_comm]
 apply sum_congr rfl;intro q _;apply sum_congr rfl;intro s _;ring
lemma row_real(N n:ℕ):(∑q:P n,(count N q:ℝ))=(N.ascFactorial n:ℝ):=by
 have H:=actual_row_sum N n
 unfold row W at H
 have E:(∑q:P n,count N q)=N.ascFactorial n:=by exact_mod_cast H
 exact_mod_cast E
lemma off_row_real(N n:ℕ):(∑q∈(univ:Finset (P n)).erase 1,(count N q:ℝ))=(N.ascFactorial n:ℝ)-(N:ℝ)^n:=by
 have H:=sum_erase_add (univ:Finset (P n)) (fun q:P n=>(count N q:ℝ)) (mem_univ (1:P n))
 rw [count_one,Nat.cast_pow,row_real] at H
 exact eq_sub_iff_add_eq.mpr H
theorem actual_marked_form_bound(N:ℕ)(v:P n→ℂ):
 ‖qform N v-(N:ℂ)^n*(eNormSq v:ℂ)‖≤((N.ascFactorial n:ℝ)-(N:ℝ)^n)*eNormSq v:=by
 have H:=sum_erase_add (univ:Finset (P n)) (fun q:P n=>W N q*corr v q) (mem_univ (1:P n))
 rw [qform_corr,←H,W_one,corr_one,add_sub_cancel_right]
 calc _≤∑q∈(univ:Finset (P n)).erase 1,‖W N q*corr v q‖:=norm_sum_le _ _
      _≤∑q∈(univ:Finset (P n)).erase 1,(count N q:ℝ)*eNormSq v:=by
         apply sum_le_sum;intro q _
         simp only [norm_mul,W,Complex.norm_natCast]
         exact mul_le_mul_of_nonneg_left (corr_bound v q) (by positivity)
      _=_:=by rw [←sum_mul,off_row_real]
def planarOrbitSq(f:Fin n→F)(v:P n→ℂ):ℝ:=(Fintype.card (Stab f):ℝ)*eNormSq (orbitAverage f v)
def rowRatio(N n:ℕ):ℝ:=(N.ascFactorial n:ℝ)/(N:ℝ)^n
theorem actual_repeated_form_bound(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(v:P n→ℂ):
 ‖Gaussian.inner (literalPacket N f v) (literalPacket N f v)-(N:ℂ)^n*(planarOrbitSq f v:ℂ)‖≤((N.ascFactorial n:ℝ)-(N:ℝ)^n)*planarOrbitSq f v:=by
 rw [actual_averaged_gram N f S]
 unfold planarOrbitSq
 push_cast
 rw [show (Fintype.card (Stab f):ℂ)*qform N (orbitAverage f v)-(N:ℂ)^n*((Fintype.card (Stab f):ℂ)*(eNormSq (orbitAverage f v):ℂ))=(Fintype.card (Stab f):ℂ)*(qform N (orbitAverage f v)-(N:ℂ)^n*(eNormSq (orbitAverage f v):ℂ)) by ring,norm_mul,Complex.norm_natCast]
 calc _≤(Fintype.card (Stab f):ℝ)*(((N.ascFactorial n:ℝ)-(N:ℝ)^n)*eNormSq (orbitAverage f v)):=mul_le_mul_of_nonneg_left (actual_marked_form_bound N _) (by positivity)
      _=_:=by ring
theorem actual_uniform_gram{N:ℕ}(hN:0<N)(f:Fin n→F)(S:Sewasured N f)(v:P n→ℂ):
 ‖Gaussian.inner (literalPacket N f v) (literalPacket N f v)/(N:ℂ)^n-(planarOrbitSq f v:ℂ)‖≤(rowRatio N n-1)*planarOrbitSq f v:=by
 have NZ:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have hR:0<(N:ℝ)^n:=by positivity
 rw [show Gaussian.inner (literalPacket N f v) (literalPacket N f v)/(N:ℂ)^n-(planarOrbitSq f v:ℂ)=(Gaussian.inner (literalPacket N f v) (literalPacket N f v)-(N:ℂ)^n*(planarOrbitSq f v:ℂ))/(N:ℂ)^n by field_simp [pow_ne_zero _ NZ] <;>ring,norm_div,norm_pow,Complex.norm_natCast]
 calc _≤(((N.ascFactorial n:ℝ)-(N:ℝ)^n)*planarOrbitSq f v)/(N:ℝ)^n:=div_le_div_of_nonneg_right (actual_repeated_form_bound N f S v) hR.le
      _=_:=by unfold rowRatio;field_simp [hR.ne'] <;>ring
#print axioms actual_marked_form_bound
#print axioms actual_repeated_form_bound
#print axioms actual_uniform_gram
end AdS5CFT4.Protected.MultiFlavorJM
