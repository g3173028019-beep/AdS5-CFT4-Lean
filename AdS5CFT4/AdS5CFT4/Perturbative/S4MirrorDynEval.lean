import AdS5CFT4.Perturbative.S4MirrorDynStages
/-! Verified exact rational numerator for the true positive-height
dynamical residue sum. Every inverse coefficient is tied to a literal
factor of the physical transfer at q=2u+i(Q+1); the sum over all four
Baxter roots uses the independently checked residue trace identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
def polePlus(Q u:ℂ):ℂ:=2*u+I*(Q+1)
def dynDRoot(Q u:ℂ):ℂ:=D Q (polePlus Q u)
def dynCRoot(Q u:ℂ):ℂ:=numFactor Q (polePlus Q u)
theorem dynD_eval(Q u:ℂ):(dynD Q).eval u=dynDRoot Q u:=by
  unfold R4.eval dynD dynDRoot polePlus D;ring_nf;simp [I_sq,I_pow_four];ring
theorem dynC_eval(Q u:ℂ)(U:P u=0):(dynC Q).eval u=dynCRoot Q u:=by
  have E:(dynC Q).eval u=dynCRoot Q u+2*P u:=by
    unfold R4.eval dynC dynCRoot polePlus numFactor A D P
    ring_nf;simp [I_sq,I_pow_four];ring
  simpa [U] using E
theorem dynL_eval(Q u:ℂ)(U:P u=0):(dynL Q).eval u=P (u+I):=by
  have E:(dynL Q).eval u=P (u+I)-P u:=by unfold R4.eval dynL P;ring_nf;simp [I_sq,I_pow_four];ring
  simpa [U] using E
theorem dynM_eval(Q u:ℂ)(U:P u=0):(dynM Q).eval u=P (u+I*Q):=by
  have E:(dynM Q).eval u=P (u+I*Q)-P u:=by unfold R4.eval dynM P;ring_nf;simp [I_sq,I_pow_four];ring
  simpa [U] using E
theorem dynR_eval(Q u:ℂ)(U:P u=0):(dynR Q).eval u=P (u+I*(Q+1)):=by
  have E:(dynR Q).eval u=P (u+I*(Q+1))-P u:=by unfold R4.eval dynR P;ring_nf;simp [I_sq,I_pow_four];ring
  simpa [U] using E
def denH(q:ℂ):ℂ:=35*q^4+130*q^2+27
def denG(q:ℂ):ℂ:=245*q^4+455*q^2+164
def denB(q:ℂ):ℂ:=35*q^4+70*q^3+85*q^2+50*q+12
theorem denH_ne(q:ℝ):denH q≠0:=by
  have E:0<35*q^4+130*q^2+27:=by positivity
  unfold denH;exact_mod_cast E.ne'
theorem denG_ne(q:ℝ):denG q≠0:=by
  have E:0<245*q^4+455*q^2+164:=by positivity
  unfold denG;exact_mod_cast E.ne'
theorem denB_ne(q:ℝ):denB q≠0:=by
  have E:35*q^4+70*q^3+85*q^2+50*q+12=35*(q+1/2)^4+(65/2)*(q+1/2)^2+27/16:=by ring
  have N:0<35*q^4+70*q^3+85*q^2+50*q+12:=by rw [E];positivity
  unfold denB;exact_mod_cast N.ne'
theorem dynD_den_factor(q:ℂ):dynDden q=denB q/35:=by unfold dynDden denB;ring
theorem dynM_den_factor(q:ℂ):dynMden q=q*denH q*denG q/8575:=by unfold dynMden denH denG;ring
theorem dynR_den_factor(q:ℂ):dynRden q=(q+1)*denH (q+1)*denG (q+1)/8575:=by unfold dynRden denH denG;ring
def plusDen(Q:ℂ):ℂ:=dynDden Q^4*dynLden Q*dynMden Q*dynRden Q
theorem plusDen_ne(q:ℝ)(N:q≠0)(M:q≠ -1):plusDen q≠0:=by
  unfold plusDen
  rw [dynD_den_factor,dynM_den_factor,dynR_den_factor,dynLden,mul_one]
  have A:(q:ℂ)≠0:=by exact_mod_cast N
  have B:(q:ℂ)+1≠0:=by
    intro E
    have C:=congrArg Complex.re E
    simp at C
    exact M (by linarith)
  have C:denH ((q:ℂ)+1)≠0:=by simpa only [Complex.ofReal_add,Complex.ofReal_one] using denH_ne (q+1)
  have E:denG ((q:ℂ)+1)≠0:=by simpa only [Complex.ofReal_add,Complex.ofReal_one] using denG_ne (q+1)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (div_ne_zero (denB_ne q) (by norm_num)))
    (div_ne_zero (mul_ne_zero (mul_ne_zero A (denH_ne q)) (denG_ne q)) (by norm_num)))
    (div_ne_zero (mul_ne_zero (mul_ne_zero B C) E) (by norm_num))
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.plusDen_ne
