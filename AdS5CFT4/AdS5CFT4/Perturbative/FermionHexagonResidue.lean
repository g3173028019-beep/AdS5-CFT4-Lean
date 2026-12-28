import AdS5CFT4.Perturbative.FermionHexagonEta

/-! The actual fermionic hexagon has a diagonal simple pole. Use
the original mass-shell difference to remove this pole exactly,
not an independent assumed residue normalization. This is the
complex spin-frame measure; it need not be individually positive. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set Filter
open scoped Topology

def fermionPhysicalHex(g p q:ℝ):ℂ:=fermionSpinHex
  (invPlus g p)⁻¹ (invMinus g p)⁻¹
  (invPlus g q)⁻¹ (invMinus g q)⁻¹
  (fermionEta g p) (fermionEta g q) (phase (theta g p q))

def fermionRegular(g p q:ℝ):ℂ:=
  (g:ℂ)*fermionEta g p*fermionEta g q*
  (1-invMinus g p*invMinus g q)*(1-invPlus g p*invPlus g q)/
  (1-invMinus g q*invPlus g p)/phase (theta g p q)
def fermionMeasure(g p:ℝ):ℂ:=I*fermionRegular g p p

theorem inverse_product_ne(g p q:ℝ):
    1-invMinus g p*invPlus g q≠0:=by
  intro E
  have H:invMinus g p*invPlus g q=1:=by linear_combination -E
  have A:=congrArg norm H
  rw [norm_mul,norm_one,invMinus_modulus,invPlus_modulus] at A
  have V:=amplitude_abs_lt_one g p
  have W:=amplitude_abs_lt_one g q
  have B:|amplitude g p| * |amplitude g q|<1:=
    (mul_le_of_le_one_right (abs_nonneg _) W.le).trans_lt V
  linarith

theorem regularized_fermion_pole {g p q:ℝ}(G:0<g)(P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0)
    (D:rapidity g p≠rapidity g q):
    ((rapidity g p:ℂ)-rapidity g q)*fermionPhysicalHex g p q=fermionRegular g p q:=by
  let xm:ℂ:=(invMinus g p)⁻¹
  let ym:ℂ:=(invMinus g q)⁻¹
  have X:xm≠0:=norm_pos_iff.mp (by linarith [physical_xm_exterior G.ne' P])
  have Y:ym≠0:=norm_pos_iff.mp (by linarith [physical_xm_exterior G.ne' Q])
  have A:(g:ℂ)*(xm+xm⁻¹)=(rapidity g p:ℂ)-I/2:=by
    simpa only [xm,inv_inv] using physical_xm_uniform G.ne' P
  have B:(g:ℂ)*(ym+ym⁻¹)=(rapidity g q:ℂ)-I/2:=by
    simpa only [ym,inv_inv] using physical_xm_uniform G.ne' Q
  have E:(rapidity g p:ℂ)-rapidity g q=(g:ℂ)*(xm-ym)*(1-xm⁻¹*ym⁻¹):=by
    rw [←shell_difference _ _ _ X Y,A,B]
    ring
  have N:ym-xm≠0:=by
    intro H
    have U:ym=xm:=sub_eq_zero.mp H
    have J:=congrArg Complex.re E
    rw [U,sub_self,mul_zero,zero_mul] at J
    simp at J
    exact D (sub_eq_zero.mp J)
  unfold fermionPhysicalHex fermionSpinHex fermionRegular
  rw [E]
  change _=_
  unfold xm ym at *
  simp only [inv_inv]
  field_simp [N,inverse_product_ne g q p,show phase (theta g p q)≠0 from Complex.exp_ne_zero _]
  <;> ring

theorem actual_fermion_measure(g p:ℝ):
    fermionMeasure g p=I*(g:ℂ)*fermionEta g p^2*
      (1-(invMinus g p)^2)*(1-(invPlus g p)^2)/(1-invMinus g p*invPlus g p):=by
  unfold fermionMeasure fermionRegular
  rw [theta_diagonal,show phase 0=1 by simp [phase],div_one]
  ring

#print axioms regularized_fermion_pole
#print axioms actual_fermion_measure
end AdS5CFT4.Perturbative.BetheFiniteG
