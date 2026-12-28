import AdS5CFT4.Perturbative.FermionFiniteGPhysicalShell
import AdS5CFT4.Perturbative.SL2FiniteGPhaseLipschitz

/-! Physical opposite-momentum pair of two fermionic impurities.
The graded cyclic condition is e^{iLp}(-S_F)=1, not e^{iLp}S_F.
Use the true complete BES phase and actual fermionic rational factor,
then establish a real integer root with a uniform separation bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set
open scoped Topology

def fermionPairAngle(g p:ℝ):ℝ:=pairExtra g p/2-2*theta g p (-p)
def fermionCap(g:ℝ):ℝ:=6*extraCap g+2*pairCap g

theorem opposite_fermion_angle(g p:ℝ):fermionAngle g (p,-p)=fermionPairAngle g p:=by
  have E:extra g (p,-p)=pairExtra g p:=opposite_extra g p
  unfold fermionAngle fermionPairAngle
  unfold extra at E
  linarith

theorem fermion_zero(g:ℝ):fermionPairAngle g 0=0:=by
  simp [fermionPairAngle,pairExtra,theta_diagonal,amplitude,ρ]

theorem fermionCap_nonneg(g:ℝ):0≤fermionCap g:=by
  have H:0≤pairCap g:=tsum_nonneg (pairMajor_nonneg g)
  unfold fermionCap extraCap ampCap
  positivity

theorem fermion_pair_lip{g G p q:ℝ}(H:|g|≤G)(P:|p|≤radius G)(Q:|q|≤radius G):
    |fermionPairAngle g p-fermionPairAngle g q|≤fermionCap g*|p-q|:=by
  have A:=pairExtra_lip (amp_small_chart H P) (amp_small_chart H Q)
  have B:=actual_pair_lipschitz H P Q
  unfold fermionPairAngle fermionCap
  rw [sub_sub_sub_comm,show pairExtra g p/2-pairExtra g q/2=(pairExtra g p-pairExtra g q)/2 by ring,←mul_sub]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_div,abs_of_nonneg (by norm_num:(0:ℝ)≤2),
    abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  nlinarith only [A,B]

def countF(g:ℝ)(L:ℕ)(p:ℝ):ℝ:=(L:ℝ)*p+fermionPairAngle g p
def rootF(g:ℝ)(L:ℕ)(p:ℝ):Prop:=
  phase p^L*(-fermionFactor g (p,-p))=1 ∧
    phase (-p)^L*(-fermionFactor g (-p,p))=1 ∧ phase p*phase (-p)=1

theorem fermion_count_strict{g G:ℝ}(H:|g|≤G)(L:ℕ)(K:fermionCap g<(L:ℝ)):
    StrictMonoOn (countF g L) (Icc (-(radius G)) (radius G)):=by
  intro p P q Q R
  have X:=fermion_pair_lip H (abs_le.mpr Q) (abs_le.mpr P)
  rw [abs_of_pos (sub_pos.mpr R)] at X
  have Y:=(abs_le.mp X).1
  unfold countF
  nlinarith [mul_pos (sub_pos.mpr K) (sub_pos.mpr R)]

theorem fermion_factor_unitary(g:ℝ)(z:ℝ×ℝ):fermionFactor g z*fermionFactor g (z.2,z.1)=1:=by
  have N(w:ℝ×ℝ):W g w≠0:=by
    intro E
    have R:=congrArg Complex.re E
    rw [(W_components g w).1,zero_re] at R
    exact (Wr_global_pos g w).ne' R
  unfold fermionFactor
  simp only [Prod.fst,Prod.snd]
  rw [theta_exchange g z.1 z.2]
  rw [show -(W g z/W g (z.2,z.1))*phase (-2*theta g z.1 z.2)*
    (-(W g (z.2,z.1)/W g z)*phase (-2* -theta g z.1 z.2))=
      (W g z/W g (z.2,z.1))*(W g (z.2,z.1)/W g z)*
        (phase (-2*theta g z.1 z.2)*phase (-2* -theta g z.1 z.2)) by ring,
    ←phase_add,show -2*theta g z.1 z.2 + -2* -theta g z.1 z.2=0 by ring]
  have O:phase 0=1:=by simp [phase]
  rw [O,mul_one]
  field_simp [N]

theorem true_fermion_cyclic(g:ℝ)(L n:ℕ)(p:ℝ)(E:countF g L p=2*π*(n:ℝ)):rootF g L p:=by
  have Z:phase (2*π)=1:=by rw [show 2*π=π+π by ring,phase_add,phase_pi];norm_num
  have V:phase (2*π*(n:ℝ))=1:=by rw [mul_comm,←phase_nat_power,Z,one_pow]
  have A:phase p^L*(-fermionFactor g (p,-p))=1:=by
    rw [actual_fermion_phase _ _ (Wr_global_pos _ _),neg_neg,opposite_fermion_angle,phase_nat_power,←phase_add]
    change phase (countF g L p)=1
    rw [E,V]
  have B:=fermion_factor_unitary g (p,-p)
  have U:phase p*phase (-p)=1:=by rw [←phase_add,add_neg_cancel];simp [phase]
  have C:phase p^L*phase (-p)^L=1:=by rw [←mul_pow,U,one_pow]
  refine ⟨A,?_,U⟩
  have F:phase p^L*(-fermionFactor g (p,-p))*(phase (-p)^L*(-fermionFactor g (-p,p)))=
    (phase p^L*phase (-p)^L)*(fermionFactor g (p,-p)*fermionFactor g (-p,p)):=by ring
  rw [A,C,show fermionFactor g (p,-p)*fermionFactor g (-p,p)=1 from B] at F
  simpa only [one_mul] using F

theorem unique_fermion_root {g G:ℝ}(H:|g|≤G)(L n:ℕ)(N:0<n)(K:fermionCap g<(L:ℝ))
    (T:2*π*(n:ℝ)<((L:ℝ)-fermionCap g)*radius G):
    ∃! p:ℝ,p∈pairChart G ∧ 0<p ∧ countF g L p=2*π*(n:ℝ) ∧ rootF g L p:=by
  have R:=radius_pos ((abs_nonneg g).trans H)
  have C:LipschitzOnWith ⟨fermionCap g,fermionCap_nonneg g⟩ (fermionPairAngle g) (Icc 0 (radius G)):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro p P q Q
    rw [Real.dist_eq,Real.dist_eq]
    change |fermionPairAngle g p-fermionPairAngle g q|≤fermionCap g*|p-q|
    exact fermion_pair_lip H (by rw [abs_of_nonneg P.1];exact P.2) (by rw [abs_of_nonneg Q.1];exact Q.2)
  have D:ContinuousOn (countF g L) (Icc 0 (radius G)):=
    (continuous_const.mul continuous_id).continuousOn.add C.continuousOn
  have A:countF g L 0=0:=by simp [countF,fermion_zero]
  have B:2*π*(n:ℝ)<countF g L (radius G):=by
    have X:=fermion_pair_lip H (show |radius G|≤radius G by rw [abs_of_pos R]) (show |(0:ℝ)|≤radius G by simpa using R.le)
    rw [fermion_zero,sub_zero,sub_zero,abs_of_pos R] at X
    have M:-fermionCap g*radius G≤fermionPairAngle g (radius G):=by linarith [(abs_le.mp X).1]
    unfold countF
    nlinarith only [T,M]
  obtain ⟨p,P,E⟩:=intermediate_value_Icc R.le D
    (show 2*π*(n:ℝ)∈Icc (countF g L 0) (countF g L (radius G)) from ⟨by rw [A];positivity,B.le⟩)
  have P0:0<p:=by
    by_contra! F
    rw [le_antisymm F P.1,A] at E
    have J:0<2*π*(n:ℝ):=by positivity
    linarith
  have P1:p<radius G:=by
    by_contra! F
    rw [le_antisymm P.2 F] at E
    linarith
  have M:p∈pairChart G:=⟨by linarith,P1⟩
  refine ⟨p,⟨M,P0,E,true_fermion_cyclic g L n p E⟩,?_⟩
  intro q Q
  exact (fermion_count_strict H L K).injOn ⟨Q.1.1.le,Q.1.2.le⟩ ⟨M.1.le,M.2.le⟩ (Q.2.2.1.trans E.symm)

#print axioms opposite_fermion_angle
#print axioms unique_fermion_root
end AdS5CFT4.Perturbative.BetheFiniteG
