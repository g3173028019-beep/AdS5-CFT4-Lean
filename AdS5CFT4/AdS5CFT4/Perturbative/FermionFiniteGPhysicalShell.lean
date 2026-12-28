import AdS5CFT4.Perturbative.FermionFiniteGScatter

/-! Bind the independently reduced fermionic scattering formula
to the actual exterior spectral roots and physical BES phase
at all real nondegenerate momenta and nonzero coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep

def fermionPhysicalSource(g p q:ℝ):ℂ:=fermionSource
  ((rapidity g p:ℂ)-rapidity g q)
  (invPlus g p)⁻¹ (invMinus g p)⁻¹
  (invPlus g q)⁻¹ (invMinus g q)⁻¹
  (phase (theta g p q))

theorem actual_fermionic_source {g p q:ℝ}(G:g≠0)
    (P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0):
    fermionPhysicalSource g p q=fermionFactor g (p,q):=by
  let xp:ℂ:=(invPlus g p)⁻¹
  let xm:ℂ:=(invMinus g p)⁻¹
  let yp:ℂ:=(invPlus g q)⁻¹
  let ym:ℂ:=(invMinus g q)⁻¹
  let d:ℂ:=(rapidity g p:ℂ)-rapidity g q
  have XP:xp≠0:=norm_pos_iff.mp (by linarith [physical_xp_exterior G P])
  have XM:xm≠0:=norm_pos_iff.mp (by linarith [physical_xm_exterior G P])
  have YP:yp≠0:=norm_pos_iff.mp (by linarith [physical_xp_exterior G Q])
  have YM:ym≠0:=norm_pos_iff.mp (by linarith [physical_xm_exterior G Q])
  have A:(g:ℂ)*(xp+xp⁻¹)=(rapidity g p:ℂ)+I/2:=by
    simpa only [xp,inv_inv] using physical_xp_uniform G P
  have B:(g:ℂ)*(xm+xm⁻¹)=(rapidity g p:ℂ)-I/2:=by
    simpa only [xm,inv_inv] using physical_xm_uniform G P
  have C:(g:ℂ)*(yp+yp⁻¹)=(rapidity g q:ℂ)+I/2:=by
    simpa only [yp,inv_inv] using physical_xp_uniform G Q
  have D:(g:ℂ)*(ym+ym⁻¹)=(rapidity g q:ℂ)-I/2:=by
    simpa only [ym,inv_inv] using physical_xm_uniform G Q
  have E:d+I=(g:ℂ)*(xp-ym)*(1-xp⁻¹*ym⁻¹):=by
    rw [←shell_difference _ _ _ XP YM,A,D]
    unfold d
    ring
  have F:d-I=(g:ℂ)*(xm-yp)*(1-xm⁻¹*yp⁻¹):=by
    rw [←shell_difference _ _ _ XM YP,B,C]
    unfold d
    ring
  have U:d+I≠0:=by
    intro H
    have T:=congrArg Complex.im H
    simp [d] at T
  have V:d-I≠0:=by
    intro H
    have T:=congrArg Complex.im H
    simp [d] at T
  unfold fermionPhysicalSource
  change fermionSource d xp xm yp ym (phase (theta g p q))=_
  rw [source_reduction (g:ℂ) d xp xm yp ym (phase (theta g p q)) (Complex.ofReal_ne_zero.mpr G) (show phase (theta g p q)≠0 from Complex.exp_ne_zero _) E F U V]
  unfold xp xm yp ym
  simp only [inv_inv]
  rw [←actual_W g (p,q)]
  have T:1-invPlus g p*invMinus g q=W g (q,p):=by rw [actual_W];ring
  rw [T]
  unfold fermionFactor
  have H:phase (-2*theta g p q)= (phase (theta g p q)^2)⁻¹:=by
    rw [pow_two,←phase_add,phase_inv_flip]
    congr 1
    ring
  rw [H,div_eq_mul_inv]
  ring

#print axioms actual_fermionic_source
end AdS5CFT4.Perturbative.BetheFiniteG
