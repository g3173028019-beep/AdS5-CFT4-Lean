import AdS5CFT4.Moduli.RadialAnnulusZeroMode
/-! Exact two-annulus elimination of the common wall value.
General real symmetric two-wall quadratic forms are genuine
Schur elimination; specific hyperbolic and BF entries follow
from the explicit independently differentiated solutions. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Set

def responseQuad(a b A B:ℝ):ℝ:=a*(A^2+B^2)-2*b*A*B
def glueValue(a1 a2 b1 b2 A C:ℝ):ℝ:=(b1*A+b2*C)/(a1+a2)

theorem actual_square_completion {a1 a2:ℝ}(hn:a1+a2≠0)(b1 b2 A B C:ℝ):
    responseQuad a1 b1 A B+responseQuad a2 b2 B C=
      (a1+a2)*(B-glueValue a1 a2 b1 b2 A C)^2+
      (a1-b1^2/(a1+a2))*A^2+(a2-b2^2/(a1+a2))*C^2-
      2*(b1*b2/(a1+a2))*A*C:=by
  unfold responseQuad glueValue
  field_simp [hn] <;>ring

theorem schur_least {a1 a2:ℝ}(hp:0<a1+a2)(b1 b2 A C:ℝ):
    IsLeast (Set.range (fun B:ℝ=>responseQuad a1 b1 A B+responseQuad a2 b2 B C))
      ((a1-b1^2/(a1+a2))*A^2+(a2-b2^2/(a1+a2))*C^2-2*(b1*b2/(a1+a2))*A*C):=by
  constructor
  · refine ⟨glueValue a1 a2 b1 b2 A C,?_⟩
    dsimp only
    rw [actual_square_completion hp.ne']
    ring
  · rintro _ ⟨B,rfl⟩
    dsimp only
    rw [actual_square_completion hp.ne']
    linarith [mul_nonneg hp.le (sq_nonneg (B-glueValue a1 a2 b1 b2 A C))]

theorem schur_strict {a1 a2:ℝ}(hp:0<a1+a2)(b1 b2 A C B:ℝ)
    (ne:B≠glueValue a1 a2 b1 b2 A C):
    responseQuad a1 b1 A B+responseQuad a2 b2 B C>
      (a1-b1^2/(a1+a2))*A^2+(a2-b2^2/(a1+a2))*C^2-2*(b1*b2/(a1+a2))*A*C:=by
  rw [actual_square_completion hp.ne']
  linarith [mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]

theorem kernel_positive {nu l:ℝ}(np:0<nu)(lp:0<l):
    0<admittance nu l ∧ 0<transfer nu l:=by
  have h:=sinh_pos_iff.mpr (mul_pos np lp)
  have c:=cosh_pos (nu*l)
  unfold admittance transfer
  exact ⟨by positivity,by positivity⟩

theorem hyper_sum_denominator {nu l1 l2:ℝ}(np:0<nu)(h1:0<l1)(h2:0<l2):
    admittance nu l1+admittance nu l2=
      nu*sinh (nu*(l1+l2))/(sinh (nu*l1)*sinh (nu*l2)):=by
  have s1:=sinh_pos_iff.mpr (mul_pos np h1)
  have s2:=sinh_pos_iff.mpr (mul_pos np h2)
  unfold admittance
  rw [mul_add,Real.sinh_add]
  field_simp [s1.ne',s2.ne'] <;>ring

theorem hyper_schur_entries {nu l1 l2:ℝ}(np:0<nu)(h1:0<l1)(h2:0<l2):
    let D:=admittance nu l1+admittance nu l2
    admittance nu l1-transfer nu l1^2/D=admittance nu (l1+l2) ∧
    admittance nu l2-transfer nu l2^2/D=admittance nu (l1+l2) ∧
    transfer nu l1*transfer nu l2/D=transfer nu (l1+l2):=by
  dsimp
  rw [hyper_sum_denominator np h1 h2]
  have s1:=sinh_pos_iff.mpr (mul_pos np h1)
  have s2:=sinh_pos_iff.mpr (mul_pos np h2)
  have ss:=sinh_pos_iff.mpr (mul_pos np (add_pos h1 h2))
  unfold admittance transfer
  constructor
  · field_simp [np.ne',s1.ne',s2.ne',ss.ne']
    rw [mul_add,Real.sinh_add,Real.cosh_add]
    ring_nf
    rw [show cosh (nu*l1)^2=sinh (nu*l1)^2+1 by linarith [Real.cosh_sq_sub_sinh_sq (nu*l1)]]
    ring
  · constructor
    · field_simp [np.ne',s1.ne',s2.ne',ss.ne']
      rw [mul_add,Real.sinh_add,Real.cosh_add]
      ring_nf
      rw [show cosh (nu*l2)^2=sinh (nu*l2)^2+1 by linarith [Real.cosh_sq_sub_sinh_sq (nu*l2)]]
      ring
    · field_simp [np.ne',s1.ne',s2.ne',ss.ne'] <;>ring

theorem hyper_glue_read {nu a b c:ℝ}(np:0<nu)(ab:a<b)(bc:b<c)(A C:ℝ):
    glueValue (admittance nu (b-a)) (admittance nu (c-b))
      (transfer nu (b-a)) (transfer nu (c-b)) A C=hv nu a c A C b:=by
  have p1:=sub_pos.mpr ab
  have p2:=sub_pos.mpr bc
  have s1:=sinh_pos_iff.mpr (mul_pos np p1)
  have s2:=sinh_pos_iff.mpr (mul_pos np p2)
  have ss:=sinh_pos_iff.mpr (mul_pos np (sub_pos.mpr (ab.trans bc)))
  unfold glueValue transfer hv
  rw [hyper_sum_denominator np p1 p2,show b-a+(c-b)=c-a by ring]
  field_simp [np.ne',s1.ne',s2.ne',ss.ne'] <;>ring

theorem hyper_actual_composition {nu a b c:ℝ}(np:0<nu)(ab:a<b)(bc:b<c)(A C:ℝ):
    IsLeast (Set.range (fun B=>subtractedAction nu 0 a b (hyperSolution nu a b A B).toProfile+
        subtractedAction nu 0 b c (hyperSolution nu b c B C).toProfile))
      (subtractedAction nu 0 a c (hyperSolution nu a c A C).toProfile):=by
  simp_rw [hyper_action np ab,hyper_action np bc,hyper_action np (ab.trans bc)]
  change IsLeast (Set.range (fun B=>responseQuad (admittance nu (b-a)) (transfer nu (b-a)) A B+
    responseQuad (admittance nu (c-b)) (transfer nu (c-b)) B C))
    (responseQuad (admittance nu (c-a)) (transfer nu (c-a)) A C)
  have h:=add_pos (kernel_positive np (sub_pos.mpr ab)).1 (kernel_positive np (sub_pos.mpr bc)).1
  have E:=schur_least h (transfer nu (b-a)) (transfer nu (c-b)) A C
  obtain ⟨e1,e2,e3⟩:=hyper_schur_entries np (sub_pos.mpr ab) (sub_pos.mpr bc)
  rw [e1,e2,e3,show b-a+(c-b)=c-a by ring] at E
  have Q:admittance nu (c-a)*A^2+admittance nu (c-a)*C^2-2*transfer nu (c-a)*A*C=
    responseQuad (admittance nu (c-a)) (transfer nu (c-a)) A C:=by unfold responseQuad;ring
  rwa [Q] at E

#print axioms schur_least
#print axioms hyper_schur_entries
#print axioms hyper_glue_read
#print axioms hyper_actual_composition
end AdS5CFT4.Moduli.RadialAnnulus
