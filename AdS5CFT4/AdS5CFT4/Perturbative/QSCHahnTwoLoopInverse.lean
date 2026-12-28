import AdS5CFT4.Perturbative.QSCHahnTwoLoopSource
/-! # Actual shifted Hahn spectral gap and exact lower-degree inverse
On each genuine Hahn polynomial of degree j<S, the operator
S(S+1)−D has the nonzero eigenvalue (S−j)(S+j+1). Eliminate
the true leading coefficient at each step and invert; uniqueness is
from the previously established uniqueness of the actual Hahn equation,
not assumed as an abstract full-rank matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

def shiftOp(S:ℕ)(p:Polynomial ℂ)(x:ℂ):ℂ:=(S:ℂ)*(S+1:ℂ)*p.eval x-D (fun z=>p.eval z) x

def hgap(S j:ℕ):ℂ:=(S:ℂ)*(S+1:ℂ)-(j:ℂ)*(j+1:ℂ)
theorem hgap_ne {S j:ℕ}(H:j<S):hgap S j≠0:=by
  have A:(j:ℝ)<S:=by exact_mod_cast H
  have B:0<(S:ℝ)+(j:ℝ)+1:=by positivity
  have P:0<((S:ℝ)-j)*((S:ℝ)+j+1):=mul_pos (sub_pos.mpr A) B
  unfold hgap
  exact_mod_cast (show (S:ℝ)*(S+1:ℝ)-(j:ℝ)*(j+1:ℝ)≠0 by nlinarith)

theorem shift_hahn(S j:ℕ)(x:ℂ):shiftOp S (fPoly j) x=hgap S j*f j x:=by
  unfold shiftOp hgap
  simp only [f_eval]
  rw [eigen]
  ring

theorem shift_add(S:ℕ)(p q:Polynomial ℂ)(x:ℂ):
    shiftOp S (p+q) x=shiftOp S p x+shiftOp S q x:=by
  unfold shiftOp
  simp only [eval_add]
  rw [Dadd]
  ring
theorem shift_sub(S:ℕ)(p q:Polynomial ℂ)(x:ℂ):
    shiftOp S (p-q) x=shiftOp S p x-shiftOp S q x:=by
  unfold shiftOp D
  simp only [eval_sub]
  ring
theorem shift_scale(S:ℕ)(c:ℂ)(p:Polynomial ℂ)(x:ℂ):
    shiftOp S (C c*p) x=c*shiftOp S p x:=by
  unfold shiftOp
  simp only [eval_mul,eval_C]
  rw [Dscale]
  ring

def topRatio(p:Polynomial ℂ)(n:ℕ):ℂ:=p.coeff n/(fPoly n).leadingCoeff
def lowerRem(p:Polynomial ℂ)(n:ℕ):Polynomial ℂ:=p-C (topRatio p n)*fPoly n
theorem lowerRem_degree {p:Polynomial ℂ}{n:ℕ}(H:p.natDegree≤n+1):
    (lowerRem p (n+1)).natDegree≤n:=by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j J
  unfold lowerRem
  rw [coeff_sub,coeff_C_mul]
  by_cases E:j=n+1
  · subst j
    have L:(fPoly (n+1)).coeff (n+1)=(fPoly (n+1)).leadingCoeff:=by
      have X:=coeff_natDegree (p:=fPoly (n+1))
      rw [degree] at X
      exact X
    rw [L];unfold topRatio
    field_simp [mt leadingCoeff_eq_zero.mp (f_nonzero (n+1))] <;>ring
  · have U:n+1<j:=by omega
    rw [coeff_eq_zero_of_natDegree_lt (H.trans_lt U),
      coeff_eq_zero_of_natDegree_lt (by rw [degree];exact U),mul_zero,sub_zero]

/-- Explicit finite recursive inverse, eliminating the genuine Hahn
leading coefficient. It uses only polynomial arithmetic and the actual
lower spectral gaps, not an arbitrary chosen solution. -/
def lowerSolve(S:ℕ):ℕ→Polynomial ℂ→Polynomial ℂ
  | 0,p=>C (p.coeff 0/((S:ℂ)*(S+1:ℂ)))
  | n+1,p=>lowerSolve S n (lowerRem p (n+1))+
    C (topRatio p (n+1)/hgap S (n+1))*fPoly (n+1)

theorem lowerSolve_valid (S n:ℕ)(H:n<S)(p:Polynomial ℂ)(P:p.natDegree≤n):
    (lowerSolve S n p).natDegree≤n∧∀x:ℂ,shiftOp S (lowerSolve S n p) x=p.eval x:=by
  induction n generalizing p with
  | zero=>
    have E:p=C (p.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
    have N:(S:ℂ)*(S+1:ℂ)≠0:=by simpa [hgap] using hgap_ne (j:=0) H
    unfold lowerSolve
    refine ⟨by simp,?_⟩
    intro x
    unfold shiftOp D
    simp only [eval_C,sub_self,mul_zero,add_zero,sub_zero]
    rw [E,eval_C]
    simp only [coeff_C_zero]
    field_simp [N] <;>ring
  | succ n ih=>
    let d:=topRatio p (n+1)
    let r:=lowerRem p (n+1)
    have R:r.natDegree≤n:=lowerRem_degree P
    obtain ⟨G,L⟩:=ih (by omega) r R
    let c:=d/hgap S (n+1)
    change (lowerSolve S n r+C c*fPoly (n+1)).natDegree≤n+1∧
      ∀x:ℂ,shiftOp S (lowerSolve S n r+C c*fPoly (n+1)) x=p.eval x
    refine ⟨?_,?_⟩
    · apply natDegree_add_le_of_degree_le (G.trans (by omega))
      exact (natDegree_C_mul_le _ _).trans (by rw [degree])
    · intro x
      rw [shift_add,L,shift_scale,shift_hahn]
      have V:c*hgap S (n+1)=d:=by dsimp [c];field_simp [hgap_ne H]
      rw [show c*(hgap S (n+1)*f (n+1) x)=d*f (n+1) x by rw [←mul_assoc,V]]
      change (lowerRem p (n+1)).eval x+topRatio p (n+1)*f (n+1) x=p.eval x
      simp only [lowerRem,eval_sub,eval_mul,eval_C,f_eval]
      ring

theorem lower_inverse (S n:ℕ)(H:n<S)(p:Polynomial ℂ)(P:p.natDegree≤n):
    ∃g:Polynomial ℂ,g.natDegree≤n∧∀x:ℂ,shiftOp S g x=p.eval x:=
  ⟨lowerSolve S n p,lowerSolve_valid S n H p P⟩

theorem lower_kernel_zero {S:ℕ}{p:Polynomial ℂ}(P:p.natDegree<S)
    (H:∀x:ℂ,shiftOp S p x=0):p=0:=by
  have E:∀x:ℂ,D (fun z=>p.eval z) x=(S:ℂ)*(S+1:ℂ)*p.eval x:=by
    intro x
    apply eq_of_sub_eq_zero
    unfold shiftOp at H
    linear_combination -(H x)
  by_cases Z:p.eval 0=0
  · exact polynomial_zero p _ Z E
  · have A:p=C (p.eval 0)*fPoly S:=by
      apply unique_normalized _ _ ((S:ℂ)*(S+1:ℂ)) (by simp [f_eval,f_zero]) E
      intro x
      simp only [eval_mul,eval_C,f_eval]
      rw [Dscale,eigen]
      ring
    rw [A,natDegree_C_mul Z,degree] at P
    omega

theorem lower_solution_unique {S:ℕ}{p q:Polynomial ℂ}(P:p.natDegree<S)(Q:q.natDegree<S)
    (H:∀x:ℂ,shiftOp S p x=shiftOp S q x):p=q:=by
  apply sub_eq_zero.mp
  apply lower_kernel_zero (S:=S)
  · exact (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨P,Q⟩)
  · intro x
    rw [shift_sub,H,sub_self]

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.lower_inverse
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.lower_solution_unique
