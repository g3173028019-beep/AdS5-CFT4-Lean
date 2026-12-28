import AdS5CFT4.Perturbative.FermionHexagonTwoPhysical
import AdS5CFT4.Perturbative.FermionFiniteGRapidityGaudin

/-! Assemble the actual source Eq.(3.13) for the selected two-opposite
pairs. Its genuine complex measures each have the paired minus sign;
with two operators those signs cancel. The source's B² divided by
the two scattering phases is *derived* to be a modulus square, and
both original rapidity-state Gaudins are positive. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex Set BES MagnonRep FermionPartition
open scoped ComplexConjugate

def fermionPairDet(g p:ℝ)(L:ℕ):ℝ:=(L:ℝ)*((L:ℝ)+deriv (fermionPairAngle g) p)/(uSlope g p)^2

def normalizedTwo(g p q:ℝ)(L M l m:ℕ):ℂ:=
  (fermionMeasure g p*fermionMeasure g (-p)*fermionMeasure g q*fermionMeasure g (-q))/
  (((fermionPairDet g p L:ℂ)*pairScatter g p 0 1)*
    ((fermionPairDet g q M:ℂ)*pairScatter g q 0 1))*(twoPhysicalB g p q l m)^2

def normalizedReal(g p q:ℝ)(L M l m:ℕ):ℝ:=
  (fermionMeasureAbs g p*fermionMeasureAbs g (-p)*fermionMeasureAbs g q*fermionMeasureAbs g (-q))/
  (fermionPairDet g p L*fermionPairDet g q M)*‖twoPhysicalB g p q l m‖^2

theorem physical_fermion_det {g G p:ℝ}(H:|g|≤G)(P:p∈pairChart G)(P0:0<p)(L:ℕ)
    (K:fermionCap g<(L:ℝ))(S:Real.sin (p/2)≠0)(T:Real.sin (-p/2)≠0):
    0<fermionPairDet g p L:=by
  have A:=fermion_rapidity_gaudin H P P0 L K S T
  have B:=A.2
  rw [A.1] at B
  exact B

theorem actual_two_normalization {g G p q:ℝ}(Gg:0<g)(H:|g|≤G)
    (P:p∈pairChart G)(Q:q∈pairChart G)(P0:0<p)(Q0:0<q)
    (L M l m:ℕ)(KL:fermionCap g<(L:ℝ))(KM:fermionCap g<(M:ℝ))
    (A:∀i:Fin 2,Real.sin (pairMom p i/2)≠0)
    (B:∀i:Fin 2,Real.sin (pairMom q i/2)≠0)
    (U:rapidity g p≠rapidity g (-p))(V:rapidity g q≠rapidity g (-q))
    (D:∀i j:Fin 2,rapidity g (pairMom p i)≠rapidity g (pairMom q j)):
    normalizedTwo g p q L M l m=(normalizedReal g p q L M l m:ℂ) ∧ 0≤normalizedReal g p q L M l m:=by
  have Pp:Real.sin (p/2)≠0:=by simpa [pairMom] using A 0
  have Pm:Real.sin (-p/2)≠0:=by simpa [pairMom] using A 1
  have Qp:Real.sin (q/2)≠0:=by simpa [pairMom] using B 0
  have Qm:Real.sin (-q/2)≠0:=by simpa [pairMom] using B 1
  have LP:=physical_fermion_det H P P0 L KL Pp Pm
  have MP:=physical_fermion_det H Q Q0 M KM Qp Qm
  have SN:pairScatter g p 0 1≠0:=norm_pos_iff.mp (by change 0<‖fermionPhysicalSource g p (-p)‖;rw [physical_fermion_unit Gg Pp Pm];norm_num)
  have TN:pairScatter g q 0 1≠0:=norm_pos_iff.mp (by change 0<‖fermionPhysicalSource g q (-q)‖;rw [physical_fermion_unit Gg Qp Qm];norm_num)
  have E:=phase_to_square SN TN (physical_partition_phase Gg A B U V D l m)
  constructor
  · unfold normalizedTwo normalizedReal
    rw [show fermionMeasure g p*fermionMeasure g (-p)*fermionMeasure g q*fermionMeasure g (-q)=
      (fermionMeasure g p*fermionMeasure g (-p))*(fermionMeasure g q*fermionMeasure g (-q)) by ring,
      actual_pair_measure_sign g p Gg,actual_pair_measure_sign g q Gg,neg_mul_neg]
    push_cast
    have J:(fermionPairDet g p L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr LP.ne'
    have K:(fermionPairDet g q M:ℂ)≠0:=Complex.ofReal_ne_zero.mpr MP.ne'
    push_cast at E
    rw [←E]
    field_simp [J,K,SN,TN]
  · unfold normalizedReal
    exact mul_nonneg (div_nonneg (by positivity [measure_abs_positive g p,measure_abs_positive g (-p),measure_abs_positive g q,measure_abs_positive g (-q)])
      (mul_nonneg LP.le MP.le)) (sq_nonneg _)

#print axioms actual_two_normalization
end AdS5CFT4.Perturbative.BetheFiniteG
