import AdS5CFT4.Perturbative.FourCuspContour

/-! # The entire string boundary is the affine Wilson polygon

A projective coordinate on each side gives an explicit interpolation. Its
full [0,1] range follows from continuity and the endpoints, so no portion
of the affine Wilson edges is prescribed independently of the string. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Set Penrose
set_option linter.unusedSimpArgs false

def weight (c q : ℝ) :=(1+q)*(1+c)/(2*(1+c*q))
def ratio (A B c q : ℝ) :=(A+B*q)/(1+c*q)
theorem split_weight {c q : ℝ} (Q : 1+c*q≠0) : 1-weight c q=(1-q)*(1-c)/(2*(1+c*q)):=by
  have D : 2*(1+c*q)≠0:=mul_ne_zero (by norm_num) Q
  apply (eq_div_iff D).2;rw [weight,sub_mul,div_mul_cancel₀ _ D];ring
theorem interpolate (A B : ℝ) {c q : ℝ} (M : 1-c≠0) (P : 1+c≠0) (Q : 1+c*q≠0) :
    ratio A B c q=(1-weight c q)*ratio A B c (-1)+weight c q*ratio A B c 1:=by
  rw [split_weight Q];simp only [ratio,weight,mul_neg_one,mul_one,←sub_eq_add_neg]
  field_simp [M,P,Q];ring

theorem weight_range {c : ℝ} (C : |c|<1) : weight c '' Icc (-1) 1=Icc 0 1:=by
  have n {q : ℝ} (Q : q∈Icc (-1) 1) : 0<1+c*q:=by
    simpa [den] using den_pos C (abs_le.mpr Q) (by norm_num : |(1:ℝ)|≤1)
  have p : 0<1+c:=by linarith [(abs_lt.mp C).1]
  have m : 0<1-c:=by linarith [(abs_lt.mp C).2]
  apply subset_antisymm
  · rintro _ ⟨q,Q,rfl⟩;constructor
    · unfold weight;exact div_nonneg (mul_nonneg (by linarith [Q.1]) p.le) (by have:=n Q;positivity)
    · have H:=split_weight (n Q).ne';have s : 0≤(1-q)*(1-c)/(2*(1+c*q)):=div_nonneg (mul_nonneg (by linarith [Q.2]) m.le) (by have:=n Q;positivity)
      linarith
  · have cts : ContinuousOn (weight c) (Icc (-1) 1):=by
      apply ContinuousOn.div (f:=fun q : ℝ=>(1+q)*(1+c)) (g:=fun q : ℝ=>2*(1+c*q)) (by fun_prop) (by fun_prop)
      intro q Q;have:=n Q;positivity
    have z : weight c (-1)=0:=by simp [weight]
    have o : weight c 1=1:=by unfold weight;simp only [mul_one];rw [show (1:ℝ)+1=2 by norm_num,div_self (by positivity)]
    have H:=intermediate_value_Icc (show (-1:ℝ)≤1 by norm_num) cts
    simpa only [z,o] using H

theorem x_edge {a b e : ℝ} (B : |b|<1) (E : |e|≤1) {q : ℝ} (Q : |q|≤1) :
    edgeX a b e q=chord (weight (b*e) q) (edgeX a b e (-1)) (edgeX a b e 1) :=by
  have m : 1-(b*e)≠0:=by simpa [den,sub_eq_add_neg] using (den_pos B E (by norm_num : |(-1:ℝ)|≤1)).ne'
  have p : 1+(b*e)≠0:=by simpa [den] using (den_pos B E (by norm_num : |(1:ℝ)|≤1)).ne'
  have n : 1+(b*e)*q≠0:=(den_pos B E Q).ne'
  funext i;fin_cases i <;>simp [edgeX,chord,mix,vec,den] <;> first
    | simpa [ratio] using interpolate 0 (a*sqrt (1+b^2)*e) m p n
    | simpa [ratio] using interpolate (a*e) 0 m p n
    | simpa [ratio] using interpolate 0 a m p n

theorem swap_edge (a b p q : ℝ) : edgeX a b q p=(![edgeX a b p q 0,edgeX a b p q 2,edgeX a b p q 1,edgeX a b p q 3] : Four) :=by
  funext i;fin_cases i <;>simp [edgeX,den,vec] <;>ring_nf
theorem y_edge {a b e : ℝ} (B : |b|<1) (E : |e|≤1) {p : ℝ} (P : |p|≤1) :
    edgeX a b p e=chord (weight (b*e) p) (edgeX a b (-1) e) (edgeX a b 1 e) :=by
  rw [swap_edge a b e p,swap_edge a b e (-1),swap_edge a b e 1,x_edge B E P]
  funext i;fin_cases i <;>rfl

end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.x_edge
#print axioms AdS5CFT4.Perturbative.FourCusp.y_edge
