import AdS5CFT4.Perturbative.FermionHexagonPhysicalWatson
import AdS5CFT4.Perturbative.BESPhysicalParity

/-! Genuine momentum reflection of the physical spin-frame fermionic
hexagon, including its complete BES phase and complex eta
normalization. This controls the conjugation of the actual N=2
partition expression without imposing bosonic absolute squares. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem fermion_phase_conj(p:ℝ):conj (phase p)=phase (-p):=by
  simp [phase,←Complex.exp_conj,map_mul,Complex.conj_I]

theorem invPlus_reflection(g p:ℝ):invPlus g (-p)= -conj (invPlus g p):=by
  rw [invPlus_flip,invF_conj]

theorem invMinus_reflection(g p:ℝ):invMinus g (-p)= -conj (invMinus g p):=by
  rw [invF_conj,invPlus_reflection,map_neg,invF_conj]

theorem fermionEta_reflection(g p:ℝ):fermionEta g (-p)=conj (fermionEta g p):=by
  unfold fermionEta
  rw [energy_even,map_mul,Complex.conj_ofReal,fermion_phase_conj,show -p/4= -(p/4) by ring]

theorem fermion_regular_reflection(g p q:ℝ):fermionRegular g (-p) (-q)=conj (fermionRegular g p q):=by
  unfold fermionRegular
  simp [fermionEta_reflection,invMinus_reflection,invPlus_reflection,theta_flip,neg_mul_neg,
    map_div,map_mul,map_sub,map_one,Complex.conj_ofReal,fermion_phase_conj]

theorem fermion_hex_reflection {g p q:ℝ}(G:0<g)
    (P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0)(D:rapidity g p≠rapidity g q):
    fermionPhysicalHex g (-p) (-q)= -conj (fermionPhysicalHex g p q):=by
  have P':Real.sin (-p/2)≠0:=by rw [show -p/2= -(p/2) by ring,Real.sin_neg];exact neg_ne_zero.mpr P
  have Q':Real.sin (-q/2)≠0:=by rw [show -q/2= -(q/2) by ring,Real.sin_neg];exact neg_ne_zero.mpr Q
  have D':rapidity g (-p)≠rapidity g (-q):=by rw [rapidity_odd,rapidity_odd];exact neg_injective.ne D
  have A:=regularized_fermion_pole G P' Q' D'
  rw [rapidity_odd,rapidity_odd,fermion_regular_reflection] at A
  push_cast at A
  have B:=congrArg conj (regularized_fermion_pole G P Q D)
  simp only [map_mul,map_sub,Complex.conj_ofReal] at B
  have N:(rapidity g p:ℂ)-rapidity g q≠0:=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne D)
  apply mul_left_cancel₀ N
  linear_combination -A+B

theorem fermion_regular_nonzero(g p q:ℝ)(G:0<g):fermionRegular g p q≠0:=by
  have N:1-invMinus g p*invMinus g q≠0:=by
    rw [invF_conj,invF_conj,←map_mul,←map_one conj,←map_sub]
    intro E
    apply physical_sameplus_ne g p q
    have F:=congrArg conj E
    simpa using F
  unfold fermionRegular
  exact div_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr G.ne') (fermionEta_nonzero g p G)) (fermionEta_nonzero g q G)) N)
    (physical_sameplus_ne g p q)) (inverse_product_ne g q p)) (Complex.exp_ne_zero _)

theorem fermion_hex_nonzero {g p q:ℝ}(G:0<g)
    (P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0)(D:rapidity g p≠rapidity g q):
    fermionPhysicalHex g p q≠0:=by
  intro E
  have A:=regularized_fermion_pole G P Q D
  rw [E,mul_zero] at A
  exact fermion_regular_nonzero g p q G A.symm

#print axioms fermion_hex_reflection
#print axioms fermion_hex_nonzero
end AdS5CFT4.Perturbative.BetheFiniteG
