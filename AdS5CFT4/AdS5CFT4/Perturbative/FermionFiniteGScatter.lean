import AdS5CFT4.Perturbative.SL2FiniteGExteriorRapidity

/-! Actual scalar SU(1|1) scattering in the spin-chain frame,
Caetano--Fleury arXiv:1607.02542 Eq.(3.18). The physical matrix
and scalar dressing prescription are explicit inputs. The two
rapidity-shifted mass-shell identities cancel the apparent rational
BDS pole exactly, leaving a different fermionic exchange phase
from SU(2) or SL(2). -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Complex Real BES MagnonRep
open scoped ComplexConjugate

def fermionSource(d Xp Xm Yp Ym σ:ℂ):ℂ:=
  -((d+I)/(d-I)*((1-Xm⁻¹*Yp⁻¹)/(1-Xp⁻¹*Ym⁻¹))^2/σ^2*
    ((Yp-Xm)/(Ym-Xp)))

theorem shell_difference(g x y:ℂ)(X:x≠0)(Y:y≠0):
    g*(x+x⁻¹)-g*(y+y⁻¹)=g*(x-y)*(1-x⁻¹*y⁻¹):=by
  field_simp [X,Y]
  <;> ring

theorem source_reduction(g d Xp Xm Yp Ym σ:ℂ)
    (G:g≠0)(S:σ≠0)
    (P:d+I=g*(Xp-Ym)*(1-Xp⁻¹*Ym⁻¹))
    (M:d-I=g*(Xm-Yp)*(1-Xm⁻¹*Yp⁻¹))
    (A:d+I≠0)(B:d-I≠0):
    fermionSource d Xp Xm Yp Ym σ= -(1-Xm⁻¹*Yp⁻¹)/(1-Xp⁻¹*Ym⁻¹)/σ^2:=by
  have X:Xp-Ym≠0:=by
    intro H
    exact A (by rw [P,H];ring)
  have Y:Xm-Yp≠0:=by
    intro H
    exact B (by rw [M,H];ring)
  have U:1-Xp⁻¹*Ym⁻¹≠0:=by
    intro H
    exact A (by rw [P,H];ring)
  have V:1-Xm⁻¹*Yp⁻¹≠0:=by
    intro H
    exact B (by rw [M,H];ring)
  have Z:Ym-Xp≠0:=sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp X))
  unfold fermionSource
  rw [P,M]
  field_simp [G,S,X,Y,U,V,Z]
  <;> ring

def fermionFactor(g:ℝ)(z:ℝ×ℝ):ℂ:=
  -(W g z/W g (z.2,z.1))*phase (-2*theta g z.1 z.2)
def fermionAngle(g:ℝ)(z:ℝ×ℝ):ℝ:=
  2*Real.arctan (Wi g z/Wr g z)-2*theta g z.1 z.2

theorem actual_fermion_phase(g:ℝ)(z:ℝ×ℝ)(P:0<Wr g z):
    fermionFactor g z= -phase (fermionAngle g z):=by
  let x:=Wr g z
  let y:=Wi g z
  have E:W g z=(x:ℂ)+(y:ℂ)*I:=
    (Complex.re_add_im (W g z)).symm.trans (by rw [(W_components g z).1,(W_components g z).2])
  have N:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr P.ne'
  have K:(x:ℂ)-(y:ℂ)*I≠0:=by
    intro H
    have R:=congrArg Complex.re H
    simp at R
    exact P.ne' R
  have R:(1:ℂ)-I*((y/x:ℝ):ℂ)≠0:=by
    intro H
    have Q:=congrArg Complex.re H
    simp at Q
  have L:phase (2*Real.arctan (y/x))=W g z/conj (W g z):=by
    rw [physical_rational_phase,E]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    rw [show (x:ℂ)+(y:ℂ)* -I=(x:ℂ)-(y:ℂ)*I by ring]
    field_simp [N,K,R]
    <;> ring
  unfold fermionFactor fermionAngle
  rw [sub_eq_add_neg,phase_add,L,W_exchange]
  ring

theorem Wr_global_pos(g:ℝ)(z:ℝ×ℝ):0<Wr g z:=by
  have A:=amplitude_abs_lt_one g z.1
  have B:=amplitude_abs_lt_one g z.2
  have T:|amplitude g z.1*amplitude g z.2*Real.cos ((z.1-z.2)/2)|<1:=by
    rw [abs_mul,abs_mul]
    have D:|amplitude g z.1| * |amplitude g z.2|<1:=
      (mul_le_of_le_one_right (abs_nonneg _) B.le).trans_lt A
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans_lt D
  unfold Wr
  linarith [(abs_lt.mp T).2]

theorem fermionFactor_unit(g:ℝ)(z:ℝ×ℝ):‖fermionFactor g z‖=1:=by
  rw [actual_fermion_phase _ _ (Wr_global_pos _ _),norm_neg]
  unfold phase
  rw [Complex.norm_exp_ofReal_mul_I]

#print axioms source_reduction
#print axioms actual_fermion_phase
#print axioms fermionFactor_unit
end AdS5CFT4.Perturbative.BetheFiniteG
