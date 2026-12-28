import AdS5CFT4.Moduli.D3MulticenterJet
/-! Actual source-free two-center harmonic function at an axis point.
The finite Cartesian Hessian is the previously differentiated
original Green warp, not a radial single-center model. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter
open Multi Finset Filter Real
open scoped Topology BigOperators

def ax(r:ℝ):D3Transverse:=r•transverseAxis 0

def P(a b:ℝ):Fin 2→D3Transverse:=![ax (-a),ax b]
def Q(c d:ℝ):Fin 2→ℝ:=![c,d]
def warp(h a b c d:ℝ)(y:D3Transverse):ℝ:=multiWarp h (P a b) (Q c d) y

theorem ax_entry(r:ℝ)(i:Fin 6):ax r i=if i=0 then r else 0:=by
  unfold ax transverseAxis
  rw [PiLp.smul_apply]
  change r*(if i=0 then (1:ℝ) else 0)=_
  split_ifs <;>ring

theorem ax_sq(r:ℝ):transverseSq (ax r)=r^2:=by
  simp [transverseSq,ax_entry,ite_pow]

theorem ax_sub(r s:ℝ):ax r-ax s=ax (r-s):=by
  unfold ax
  rw [sub_smul]

theorem dr_zero(a b:ℝ):
    dr (P a b) 0 0=ax a ∧ dr (P a b) 0 1=ax (-b):=by
  unfold dr P
  simp [ax]

theorem zero_regular {a b:ℝ}(ap:0<a)(bp:0<b):
    ∀i, (0:D3Transverse)≠P a b i:=by
  intro i
  fin_cases i
  · intro E
    have F:=congrArg (fun y:D3Transverse=>y 0) E
    simp [P,ax_entry] at F
    linarith
  · intro E
    have F:=congrArg (fun y:D3Transverse=>y 0) E
    simp [P,ax_entry] at F
    linarith

theorem grad_axis0 {a b:ℝ}(ap:0<a)(bp:0<b)(c d:ℝ)(i:Fin 6):
    grad (P a b) (Q c d) 0 i=
      if i=0 then -4*c/a^5+4*d/b^5 else 0:=by
  obtain ⟨A,B⟩:=dr_zero a b
  simp only [grad,Fin.sum_univ_two,Q,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons,Matrix.cons_val_one,A,B,gd,ax_entry,ax_sq,neg_sq]
  split_ifs <;>field_simp [ap.ne',bp.ne'] <;>ring

def strength(a b c d:ℝ):ℝ:=c/a^6+d/b^6

theorem hessian_axis0 {a b:ℝ}(ap:0<a)(bp:0<b)(c d:ℝ)(i j:Fin 6):
    hess (P a b) (Q c d) 0 i j=
      if i=j then (if i=0 then 20 else -4)*strength a b c d else 0:=by
  obtain ⟨A,B⟩:=dr_zero a b
  simp only [hess,Fin.sum_univ_two,Q,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons,Matrix.cons_val_one,A,B,hd,ax_entry,ax_sq,neg_sq,strength]
  by_cases hij:i=j
  · subst j; by_cases hi:i=0 <;>simp [hi,←pow_mul] <;>field_simp [ap.ne',bp.ne'] <;>ring
  · by_cases hi:i=0 <;>by_cases hj:j=0 <;>simp_all [←pow_mul]

theorem actual_critical_hessian {a b c d:ℝ}(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
    (balance:c/a^5=d/b^5):
    (∀i,grad (P a b) (Q c d) 0 i=0) ∧
    hess (P a b) (Q c d) 0 0 0>0 ∧
    (∀i:Fin 6,i≠0→hess (P a b) (Q c d) 0 i i<0) ∧
    (∀i j:Fin 6,i≠j→hess (P a b) (Q c d) 0 i j=0):=by
  have S:0<strength a b c d:=by unfold strength;positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [grad_axis0 ap bp]
    split_ifs
    · linear_combination -4*balance
    · rfl
  · rw [hessian_axis0 ap bp c d (0:Fin 6) 0];simp;positivity
  · intro i h
    rw [hessian_axis0 ap bp];simp [h];linarith
  · intro i j h
    rw [hessian_axis0 ap bp];simp [h]

#print axioms grad_axis0
#print axioms hessian_axis0
#print axioms actual_critical_hessian
end AdS5CFT4.Moduli.TwoCenter
