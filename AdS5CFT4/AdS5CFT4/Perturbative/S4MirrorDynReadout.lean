import AdS5CFT4.Perturbative.S4MirrorDynEval
/-! Verified exact rational numerator for the true positive-height
dynamical residue sum. Every inverse coefficient is tied to a literal
factor of the physical transfer at q=2u+i(Q+1); the sum over all four
Baxter roots uses the independently checked residue trace identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
theorem eval_inverse(a b:R4)(d u:ℂ)(U:P u=0)(A:a.eval u≠0)(E:a.mul b=R4.const d):
    b.eval u=d/a.eval u:=by
  have V:=congrArg (fun r:R4=>r.eval u) E
  rw [R4.eval_mul _ _ _ U,R4.eval_const] at V
  apply (eq_div_iff A).2
  rwa [mul_comm]
theorem stage_eval(Q u:ℂ)(U:P u=0):
    (dynStage7 Q).eval u=(dynC Q).eval u^2*(dynDinv Q).eval u^4*
      (dynLinv Q).eval u*(dynMinv Q).eval u*(dynRinv Q).eval u:=by
  rw [←dyn_stage7,R4.eval_mul _ _ _ U,←dyn_stage6,R4.eval_mul _ _ _ U,←dyn_stage5,R4.eval_mul _ _ _ U,
    ←dyn_stage4,R4.eval_mul _ _ _ U,←dyn_stage3,R4.eval_mul _ _ _ U,←dyn_stage2,R4.eval_mul _ _ _ U,
    ←dyn_stage1,R4.eval_mul _ _ _ U,←dyn_stage0,R4.eval_mul _ _ _ U]
  ring
/-- Rational local coefficient with the physical derivative P'(u). -/
def plusRes(Q u:ℂ):ℂ:=32*Q^2*dynCRoot Q u^2/
    (dynDRoot Q u^4 * P (u+I) *P (u+I*Q)*P (u+I*(Q+1))*Pprime u)
theorem root_factor_nonzero(q:ℝ)(N:q≠0)(M:q≠ -1)(i:Fin 4):
    dynDRoot q (root4 i)≠0 ∧ P (root4 i+I)≠0 ∧ P (root4 i+I*(q:ℂ))≠0 ∧ P (root4 i+I*((q:ℂ)+1))≠0:=by
  have U:=physical_real i
  refine ⟨?_,P_ne (by simp [Complex.add_im,U]),P_ne (by simpa [Complex.add_im,Complex.mul_im,U] using N),
    P_ne (by simp [Complex.add_im,Complex.mul_im,U];intro J;exact M (by linarith))⟩
  unfold dynDRoot D
  have E:(polePlus q (root4 i))^2+(q:ℂ)^2=(polePlus q (root4 i)-I*(q:ℂ))*(polePlus q (root4 i)+I*(q:ℂ)):=by ring_nf;rw [I_sq];ring
  rw [E]
  have A:(root4 i).re≠0:=by
    intro E
    exact physical_ne i (Complex.ext (by simpa using E) (by simpa using U))
  apply mul_ne_zero
  · intro H;have J:=congrArg Complex.re H;simp [polePlus,Complex.add_re,Complex.sub_re,Complex.mul_re] at J;exact A (by linarith)
  · intro H;have J:=congrArg Complex.re H;simp [polePlus,Complex.add_re,Complex.sub_re,Complex.mul_re] at J;exact A (by linarith)
theorem scalar_certificate(k c d l m r p nd nl nm nr:ℂ)
    (A:d≠0)(B:l≠0)(C:m≠0)(E:r≠0)(F:p≠0)(G:nd^4*nl*nm*nr≠0):
    k*c^2/(d^4*l*m*r*p)=
      (k/(nd^4*nl*nm*nr))*(c^2*(nd/d)^4*(nl/l)*(nm/m)*(nr/r)/p):=by
  have X:nd≠0:=by intro J;simp [J] at G
  have Y:nl≠0:=by intro J;simp [J] at G
  have Z:nm≠0:=by intro J;simp [J] at G
  have W:nr≠0:=by intro J;simp [J] at G
  field_simp [A,B,C,E,F,G,X,Y,Z,W] <;>ring
theorem plusRes_readout(q:ℝ)(N:q≠0)(M:q≠ -1)(i:Fin 4):
    plusRes q (root4 i)= (32*(q:ℂ)^2/plusDen q)*((dynStage7 q).eval (root4 i)/Pprime (root4 i)):=by
  let u:=root4 i
  have U:=physical_roots i
  obtain ⟨A,B,C,E⟩:=root_factor_nonzero q N M i
  have F:=root_derivative_ne i
  have G:=plusDen_ne q N M
  have DA:(dynD q).eval u≠0:=by rw [dynD_eval];exact A
  have LB:(dynL q).eval u≠0:=by rw [dynL_eval _ _ U];exact B
  have MC:(dynM q).eval u≠0:=by rw [dynM_eval _ _ U];exact C
  have RE:(dynR q).eval u≠0:=by rw [dynR_eval _ _ U];exact E
  have Din:=eval_inverse (dynD q) (dynDinv q) (dynDden q) u U DA (dynD_inverse q)
  have Lin:=eval_inverse (dynL q) (dynLinv q) (dynLden q) u U LB (dynL_inverse q)
  have Min:=eval_inverse (dynM q) (dynMinv q) (dynMden q) u U MC (dynM_inverse q)
  have Rin:=eval_inverse (dynR q) (dynRinv q) (dynRden q) u U RE (dynR_inverse q)
  change plusRes q u=(32*(q:ℂ)^2/plusDen q)*((dynStage7 q).eval u/Pprime u)
  rw [stage_eval _ _ U,dynC_eval _ _ U,Din,Lin,Min,Rin,dynD_eval,dynL_eval _ _ U,dynM_eval _ _ U,dynR_eval _ _ U]
  exact scalar_certificate (32*(q:ℂ)^2) _ _ _ _ _ _ _ _ _ _ A B C E F G
theorem plus_root_sum(q:ℝ)(N:q≠0)(M:q≠ -1):
    (∑i:Fin 4,plusRes q (root4 i))=
      (32*(q:ℂ)^2/plusDen q)*((12/35:ℂ)*(dynStage7 q).c3):=by
  simp_rw [plusRes_readout q N M,←mul_sum,R4.trace]
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.plus_root_sum
