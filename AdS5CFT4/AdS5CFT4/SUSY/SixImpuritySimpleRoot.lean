import AdS5CFT4.SUSY.SixImpurityD4Polynomial
/-! The three one-loop selected physical eigenvalues are genuine
simple real roots. Reuse the independently checked actual
one-loop three-root theorem; derive the factorization and actual
nonzero derivative algebraically, not merely from approximate
root plots or the formal genus expansion. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity

def slope0 (n a x:ℝ):ℝ:=x^2+a*x+a^2-8*(x+a)+(20-10/n^2)
def prime0 (n x:ℝ):ℝ:=3*x^2-16*x+(20-10/n^2)
lemma p0_diff (n a x:ℝ):p0 n x-p0 n a=(x-a)*slope0 n a x:=by
  unfold p0 slope0;ring
lemma p0_prime_eq (n x:ℝ):prime0 n x=slope0 n x x:=by unfold prime0 slope0;ring

lemma three_roots {n:ℝ}(h:4≤n):
    ∃a b c:ℝ,0<a∧a<2∧2<b∧b<3∧3<c∧c<5∧p0 n a=0∧p0 n b=0∧p0 n c=0:=by
  obtain ⟨A,B,C,hA,hA2,hB,hB3,hC,hC5,EA,EB,EC⟩:=AdS5CFT4.Perturbative.SixMix.positive_roots h
  have hn:0<n:=by linarith
  have H (x:ℝ)(E:AdS5CFT4.Perturbative.SixMix.cubic n x=0):p0 n (x/(2*n))=0:=by
    have Q:=one_loop_pencil n (x/(2*n)) hn.ne'
    have X:2*n*(x/(2*n))=x:=by field_simp [hn.ne']
    rw [X,E] at Q
    exact (mul_eq_zero.mp Q.symm).resolve_left (pow_ne_zero _ (by positivity))
  refine ⟨A/(2*n),B/(2*n),C/(2*n),by positivity,?_,?_,?_,?_,?_,H A EA,H B EB,H C EC⟩
  · apply (div_lt_iff₀ (by positivity)).2
    linarith
  · apply (lt_div_iff₀ (by positivity)).2
    linarith
  · apply (div_lt_iff₀ (by positivity)).2
    linarith
  · apply (lt_div_iff₀ (by positivity)).2
    linarith
  · apply (div_lt_iff₀ (by positivity)).2
    linarith


lemma slope_factor {n a b c:ℝ}(ha:p0 n a=0)(hb:p0 n b=0)(hc:p0 n c=0)
    (BA:b≠a)(CA:c≠a)(BC:b≠c)(x:ℝ):slope0 n a x=(x-b)*(x-c):=by
  have B:slope0 n a b=0:=by
    have E:=p0_diff n a b
    rw [ha,hb,sub_self] at E
    exact (mul_eq_zero.mp E.symm).resolve_left (sub_ne_zero.mpr BA)
  have C:slope0 n a c=0:=by
    have E:=p0_diff n a c
    rw [ha,hc,sub_self] at E
    exact (mul_eq_zero.mp E.symm).resolve_left (sub_ne_zero.mpr CA)
  have E:slope0 n a b-slope0 n a c=(b-c)*(a+b+c-8):=by unfold slope0;ring
  rw [B,C,sub_self] at E
  have S:a+b+c-8=0:=(mul_eq_zero.mp E.symm).resolve_left (sub_ne_zero.mpr BC)
  have T:slope0 n a x-(x-b)*(x-c)=(x-b)*(a+b+c-8)+slope0 n a b:=by unfold slope0;ring
  rw [S,B,mul_zero,add_zero] at T
  exact sub_eq_zero.mp T

theorem root_factor {n a b c:ℝ}(ha:p0 n a=0)(hb:p0 n b=0)(hc:p0 n c=0)
    (BA:b≠a)(CA:c≠a)(BC:b≠c)(x:ℝ):p0 n x=(x-a)*(x-b)*(x-c):=by
  have T:=p0_diff n a x
  rw [ha,sub_zero,slope_factor ha hb hc BA CA BC] at T
  rw [mul_assoc]
  exact T

theorem simple_positive_root {n x:ℝ}(h:4≤n)(H:p0 n x=0):0<x∧prime0 n x≠0:=by
  obtain ⟨a,b,c,ha,ha2,hb,hb3,hc,hc5,A,B,C⟩:=three_roots h
  have BA:b≠a:=by linarith
  have CA:c≠a:=by linarith
  have BC:b≠c:=by linarith
  rw [root_factor A B C BA CA BC] at H
  rcases mul_eq_zero.mp H with H|H
  · rcases mul_eq_zero.mp H with H|H
    · obtain rfl:=sub_eq_zero.mp H
      exact ⟨ha,by rw [p0_prime_eq,slope_factor A B C BA CA BC];exact mul_ne_zero (sub_ne_zero.mpr BA.symm) (sub_ne_zero.mpr CA.symm)⟩
    · obtain rfl:=sub_eq_zero.mp H
      exact ⟨by linarith,by rw [p0_prime_eq,slope_factor B A C BA.symm BC.symm CA.symm];exact mul_ne_zero (sub_ne_zero.mpr BA) (sub_ne_zero.mpr BC)⟩
  · obtain rfl:=sub_eq_zero.mp H
    exact ⟨by linarith,by rw [p0_prime_eq,slope_factor C A B CA.symm BC BA.symm];exact mul_ne_zero (sub_ne_zero.mpr CA) (sub_ne_zero.mpr BC.symm)⟩

#print axioms three_roots
#print axioms simple_positive_root
end AdS5CFT4.SUSY.SixImpurity
