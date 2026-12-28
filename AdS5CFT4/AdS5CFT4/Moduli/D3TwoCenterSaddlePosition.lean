import AdS5CFT4.Moduli.D3TwoCenterSaddleGeometry
/-! For arbitrary positive two charges and any nonzero separation,
the critical point has the true fifth-root distance ratio. The
critical point is unique on the source-free intervening axis. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter
open Multi Real Finset

def rootFive(q:ℝ):ℝ:=q^(1/5:ℝ)
theorem rootFive_pos {q:ℝ}(qp:0<q):0<rootFive q:=rpow_pos_of_pos qp _
theorem rootFive_pow {q:ℝ}(qp:0<q):(rootFive q)^5=q:=by
  unfold rootFive
  rw [←rpow_natCast,←rpow_mul qp.le]
  norm_num

theorem balanced_lengths {L c d:ℝ}(Lp:0<L)(cp:0<c)(dp:0<d):
    ∃a b:ℝ,0<a ∧ 0<b ∧ a+b=L ∧ c/a^5=d/b^5:=by
  let x:=rootFive c
  let y:=rootFive d
  have xp:0<x:=rootFive_pos cp
  have yp:0<y:=rootFive_pos dp
  let a:=L*x/(x+y)
  let b:=L*y/(x+y)
  have S:0<x+y:=add_pos xp yp
  have ap:0<a:=div_pos (mul_pos Lp xp) S
  have bp:0<b:=div_pos (mul_pos Lp yp) S
  refine ⟨a,b,ap,bp,?_ ,?_⟩
  · dsimp [a,b]
    field_simp [S.ne']
  · have X:x^5=c:=rootFive_pow cp
    have Y:y^5=d:=rootFive_pow dp
    rw [←X,←Y]
    dsimp [a,b]
    field_simp [S.ne',xp.ne',yp.ne',Lp.ne'] <;>ring

theorem grad_axis_between {a b t:ℝ}(ap:0<a+t)(bp:0<b-t)(c d:ℝ)(i:Fin 6):
    grad (P a b) (Q c d) (ax t) i=
      if i=0 then -4*c/(a+t)^5+4*d/(b-t)^5 else 0:=by
  have A:dr (P a b) (ax t) 0=ax (a+t):=by
    simp [dr,P,ax_sub]
    congr 1;ring
  have B:dr (P a b) (ax t) 1=ax (-(b-t)):=by
    simp [dr,P,ax_sub]
  simp only [grad,Fin.sum_univ_two,Q,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons,Matrix.cons_val_one,A,B,gd,ax_entry,ax_sq,neg_sq]
  split_ifs <;>field_simp [ap.ne',bp.ne'] <;>ring

theorem axis_unique {a b t c d:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
    (balance:c/a^5=d/b^5)(a0:0<a+t)(b0:0<b-t):
    grad (P a b) (Q c d) (ax t) 0=0 ↔ t=0:=by
  rw [grad_axis_between a0 b0 c d 0]
  simp only [ite_true]
  constructor
  · intro E
    have E0:c/(a+t)^5=d/(b-t)^5:=by linear_combination -E/4
    rcases lt_trichotomy t 0 with n|n|n
    · have F:c/a^5<c/(a+t)^5:=
        div_lt_div_of_pos_left cp (pow_pos a0 5) (pow_lt_pow_left₀ (by linarith:a+t<a) a0.le (by norm_num:5≠0))
      have G:d/(b-t)^5<d/b^5:=
        div_lt_div_of_pos_left dp (pow_pos bp 5) (pow_lt_pow_left₀ (by linarith:b<b-t) bp.le (by norm_num:5≠0))
      rw [balance,E0] at F
      exact (lt_asymm F G).elim
    · exact n
    · have F:c/(a+t)^5<c/a^5:=
        div_lt_div_of_pos_left cp (pow_pos ap 5) (pow_lt_pow_left₀ (by linarith:a<a+t) ap.le (by norm_num:5≠0))
      have G:d/b^5<d/(b-t)^5:=
        div_lt_div_of_pos_left dp (pow_pos b0 5) (pow_lt_pow_left₀ (by linarith:b-t<b) b0.le (by norm_num:5≠0))
      rw [balance,E0] at F
      exact (lt_asymm F G).elim
  · rintro rfl
    simp only [add_zero,sub_zero]
    linear_combination -4*balance

#print axioms balanced_lengths
#print axioms grad_axis_between
#print axioms axis_unique
end AdS5CFT4.Moduli.TwoCenter
