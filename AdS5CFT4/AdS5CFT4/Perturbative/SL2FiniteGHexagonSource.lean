import AdS5CFT4.Perturbative.SL2FiniteGPhaseCorrection

/-! Binding of the literal regularized SL(2) h-factor to the corrected
phase in the physical momentum variables. BKV Eq.(3), Appendix I and
the regularization identity checked in HexagonPhysicalFactor.
The h bootstrap and the source identification of physical exterior
roots/charge convention are inputs to this local binding. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set Filter

def sameZ(g:ℝ)(z:ℝ×ℝ):ℂ:=
  (1-invMinus g z.1*invMinus g z.2)*(1-invPlus g z.1*invPlus g z.2)
def hMom(g:ℝ)(z:ℝ×ℝ):ℂ:=
  let d:ℂ:=((rapidity g z.1-rapidity g z.2:ℝ):ℂ)
  d/(d-I) * (W g z)^2/(sameZ g z*phase (theta g z.1 z.2))

theorem sameZ_exchange(g:ℝ)(z:ℝ×ℝ):sameZ g (z.2,z.1)=sameZ g z:=by
  unfold sameZ
  ring

theorem W_ne {g G:ℝ}(H:|g| ≤ G){z:ℝ×ℝ}(P:z∈jointChart G):W g z≠0:=by
  intro E
  have T:=congrArg Complex.re E
  rw [(W_components g z).1,Complex.zero_re] at T
  linarith [Wr_bound H P]

theorem allZ_ne {a b:ℂ}(A:‖a‖ ≤ 1/2)(B:‖b‖ ≤ 1/2):1-a*b≠0:=by
  intro H
  have F:a*b=1:=by linear_combination -H
  have E:=congrArg norm F
  rw [norm_mul,norm_one] at E
  have T:=mul_le_mul A B (norm_nonneg _) (by norm_num:0 ≤ (1:ℝ)/2)
  linarith

theorem sameZ_ne {g G:ℝ}(H:|g| ≤ G){z:ℝ×ℝ}(P:z∈jointChart G):sameZ g z≠0:=by
  have A:=amp_small_chart H (pairChart_closed_bound P.1)
  have B:=amp_small_chart H (pairChart_closed_bound P.2)
  have M1:‖invMinus g z.1‖ ≤ 1/2:=(invMinus_modulus g z.1).trans_le A
  have M2:‖invMinus g z.2‖ ≤ 1/2:=(invMinus_modulus g z.2).trans_le B
  have P1:‖invPlus g z.1‖ ≤ 1/2:=(invPlus_modulus g z.1).trans_le A
  have P2:‖invPlus g z.2‖ ≤ 1/2:=(invPlus_modulus g z.2).trans_le B
  exact mul_ne_zero (allZ_ne M1 M2) (allZ_ne P1 P2)

private theorem ratio_algebra(d w v s r q k:ℂ)(D:d≠0)(U:d-I≠0)(V:d+I≠0)
    (W:w≠0)(B:v≠0)(S:s≠0)(R:r≠0)(Q:q≠0)(K:k*r=q):
    (d/(d-I)*w^2/(s*r))/((-d)/((-d)-I)*v^2/(s*q))=
      (d+I)/(d-I)*k*(w/v)^2:=by
  rw [show -d-I= -(d+I) by ring,neg_div_neg_eq]
  field_simp [D,U,V,W,B,S,R,Q] 
  rw [←K]
  ring

theorem SL2_h_ratio {g G:ℝ}(H:|g| ≤ G){z:ℝ×ℝ}(P:z∈jointChart G)
    (N:rapidity g z.1-rapidity g z.2≠0):
    hMom g z/hMom g (z.2,z.1)=factorSL2 g z:=by
  have X:W g z≠0:=W_ne H P
  have Y:W g (z.2,z.1)≠0:=W_ne H ⟨P.2,P.1⟩
  have T:=sameZ_ne H P
  let d:=rapidity g z.1-rapidity g z.2
  have D:(d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr N
  have U:(d:ℂ)-I≠0:=rational_no_pole d
  have V:(d:ℂ)+I≠0:=by intro E;have F:=congrArg Complex.im E;simp at F
  let t:=theta g z.1 z.2
  have R:phase t≠0:=exp_ne_zero _
  have Q:phase (-t)≠0:=exp_ne_zero _
  have A:phase (2*t)*phase (-4*t)=phase (-2*t):=by rw [←phase_add];congr 1;ring
  have B:phase (-2*t)*phase t=phase (-t):=by rw [←phase_add];congr 1;ring
  unfold hMom factorSL2 pairFactor
  rw [sameZ_exchange g z,theta_exchange g z.1 z.2,show rapidity g z.2-rapidity g z.1= -d by unfold d;ring]
  change (((d:ℂ)/((d:ℂ)-I)*(W g z)^2/(sameZ g z*phase t))/
    ((((-d:ℝ):ℂ)/(((-d:ℝ):ℂ)-I)*(W g (z.2,z.1))^2/(sameZ g z*phase (-t)))))=
    ((d:ℂ)+I)/((d:ℂ)-I)*phase (2*t)*phase (-4*t)*(W g z/W g (z.2,z.1))^2
  rw [mul_assoc (((d:ℂ)+I)/((d:ℂ)-I)),A,Complex.ofReal_neg]
  exact ratio_algebra _ _ _ _ _ _ _ D U V X Y T R Q B

#print axioms SL2_h_ratio
end AdS5CFT4.Perturbative.BetheFiniteG
