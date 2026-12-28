import AdS5CFT4.Perturbative.SL2BMNUniformPhase

/-! The actual SL(2) scalar factor is valid on the scaled chart even
outside the fixed-g small-amplitude patch. Strict spectral-disk
positivity suffices to fix the real arctan branch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem Wr_global_pos(g:ℝ)(z:ℝ×ℝ):0<Wr g z:=by
  have A:=amplitude_abs_lt_one g z.1
  have B:=amplitude_abs_lt_one g z.2
  have T:|amplitude g z.1*amplitude g z.2*Real.cos ((z.1-z.2)/2)|<1:=by
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans_lt
      ((mul_le_of_le_one_right (abs_nonneg _) B.le).trans_lt A)
  unfold Wr
  linarith [(abs_lt.mp T).2]

theorem actual_SL2_phase_global(g:ℝ)(z:ℝ×ℝ)
    (N:rapidity g z.1-rapidity g z.2≠0):
    phase (angleSL2 g z)=factorSL2 g z:=by
  unfold angleSL2 factorSL2
  rw [phase_add,sub_eq_add_neg,phase_add,pair_angle_actual _ _ N,
    extra_phase _ _ (Wr_global_pos _ _),show -(4*theta g z.1 z.2)= -4*theta g z.1 z.2 by ring]

theorem angleSL2_exchange(g:ℝ)(z:ℝ×ℝ):angleSL2 g (z.2,z.1)= -angleSL2 g z:=by
  unfold angleSL2 pairAngle extra Wr Wi
  simp only [Prod.fst,Prod.snd,theta_exchange g z.1 z.2,
    show rapidity g z.2-rapidity g z.1= -(rapidity g z.1-rapidity g z.2) by ring,
    show (z.2-z.1)/2= -((z.1-z.2)/2) by ring,Real.cos_neg,Real.sin_neg]
  rw [div_neg,Real.arctan_neg,show amplitude g z.2*amplitude g z.1=amplitude g z.1*amplitude g z.2 by ring]
  rw [show -(amplitude g z.1*amplitude g z.2* -Real.sin ((z.1-z.2)/2))=
    - (-(amplitude g z.1*amplitude g z.2* Real.sin ((z.1-z.2)/2))) by ring,
    neg_div,Real.arctan_neg]
  ring

set_option backward.isDefEq.respectTransparency true in
theorem SL2_cyclic_global{g p:ℝ}(P:0<p)(P1:p≤1)(L n:ℕ)
    (E:countSL2 g L p=2*Real.pi*(n:ℝ)):rootSL2 g L p:=by
  have N:rapidity g p-rapidity g (-p)≠0:=by rw [rapidity_odd];linarith [positive_rapidity (g:=g) P P1]
  have M:rapidity g (-p)-rapidity g p≠0:=by exact sub_ne_zero.mpr (sub_ne_zero.mp N).symm
  have Z:phase (2*Real.pi)=1:=by rw [show 2*Real.pi=Real.pi+Real.pi by ring,phase_add,phase_pi];norm_num
  have V:phase (2*Real.pi*(n:ℝ))=1:=by rw [mul_comm,←phase_nat_power,Z,one_pow]
  have F:phase (anglePairSL2 g p)=factorSL2 g (p,-p):=by
    rw [←opposite_SL2 P P1]
    exact actual_SL2_phase_global g (p,-p) N
  have Fm:phase (-anglePairSL2 g p)=factorSL2 g (-p,p):=by
    rw [←opposite_SL2 P P1,←angleSL2_exchange g (p,-p)]
    exact actual_SL2_phase_global g (-p,p) M
  refine ⟨?_,?_,?_⟩
  · rw [←F,phase_nat_power,←phase_add]
    change phase (countSL2 g L p)=1
    rw [E,V]
  · rw [←Fm,phase_nat_power,←phase_add]
    rw [show (L:ℝ)* -p+ -anglePairSL2 g p= -countSL2 g L p by unfold countSL2;ring,E]
    have H:phase (-(2*Real.pi*(n:ℝ)))*phase (2*Real.pi*(n:ℝ))=1:=by
      rw [←phase_add,neg_add_cancel];simp [phase]
    simpa only [V,mul_one] using H
  · rw [←phase_add,add_neg_cancel];simp [phase]

#print axioms actual_SL2_phase_global
#print axioms SL2_cyclic_global
end AdS5CFT4.Perturbative.BetheFiniteG
