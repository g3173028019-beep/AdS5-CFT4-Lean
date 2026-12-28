import AdS5CFT4.Perturbative.SL2FiniteGPhysicalGaudin

/-! For sufficiently long SL(2) asymptotic chains each fixed positive
mode has a real nonzero opposite-momentum root on the physical chart.
Count is Lp+arg(S_SL2) according to the source Eq.(32); this is
different from the SU(2) Bethe–Yang convention used earlier. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set Filter
open scoped Topology

def countSL2(g:ℝ)(L:ℕ)(p:ℝ):ℝ:=(L:ℝ)*p+anglePairSL2 g p
def rootSL2(g:ℝ)(L:ℕ)(p:ℝ):Prop:=
  phase p^L*factorSL2 g (p,-p)=1 ∧ phase (-p)^L*factorSL2 g (-p,p)=1 ∧ phase p*phase (-p)=1

theorem SL2_zero(g:ℝ):anglePairSL2 g 0=0:=by
  simp [anglePairSL2,zero_angle,theta_diagonal,pairExtra,amplitude,ρ]

theorem SL2_count_strict{g G:ℝ}(H:|g| ≤ G)(L:ℕ)(K:capSL2 g<(L:ℝ)):
    StrictMonoOn (countSL2 g L) (Icc (-(radius G)) (radius G)):=by
  intro p P q Q R
  have X:=anglePairSL2_lip H (abs_le.mpr Q) (abs_le.mpr P)
  rw [abs_of_pos (sub_pos.mpr R)] at X
  have Y:= (abs_le.mp X).1
  unfold countSL2
  nlinarith [mul_pos (sub_pos.mpr K) (sub_pos.mpr R)]

theorem SL2_factor_unitary{g G:ℝ}(H:|g| ≤ G){z:ℝ×ℝ}(P:z∈jointChart G):
    factorSL2 g z*factorSL2 g (z.2,z.1)=1:=by
  have A:W g z≠0:=by
    intro E;have T:=congrArg Complex.re E
    rw [(W_components g z).1,Complex.zero_re] at T
    linarith [Wr_bound H P]
  have B:W g (z.2,z.1)≠0:=by
    intro E;have T:=congrArg Complex.re E
    rw [(W_components g (z.2,z.1)).1,Complex.zero_re] at T
    linarith [Wr_bound H (show (z.2,z.1)∈jointChart G from ⟨P.2,P.1⟩)]
  unfold factorSL2
  simp only [Prod.fst,Prod.snd]
  rw [theta_exchange g z.1 z.2]
  rw [show pairFactor g z.1 z.2 * phase (-4*theta g z.1 z.2)*(W g z/W g (z.2,z.1))^2*
    (pairFactor g z.2 z.1*phase (-4* -theta g z.1 z.2)*(W g (z.2,z.1)/W g z)^2)=
    (pairFactor g z.1 z.2*pairFactor g z.2 z.1)*(phase (-4*theta g z.1 z.2)*phase (-4* -theta g z.1 z.2))*
      ((W g z/W g (z.2,z.1))^2*(W g (z.2,z.1)/W g z)^2) by ring,
    pairFactor_unitary,←phase_add,show -4*theta g z.1 z.2 + -4* -theta g z.1 z.2=0 by ring]
  have O:phase 0=1:=by simp [phase]
  rw [O,one_mul]
  field_simp [A,B]

theorem SL2_true_cyclic{g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p)
    (L n:ℕ)(E:countSL2 g L p=2*π*(n:ℝ)):rootSL2 g L p:=by
  have R:=radius_le_one ((abs_nonneg g).trans H)
  have Q:p ≤ 1:=(le_abs_self _).trans ((pairChart_closed_bound P).trans R)
  have N:rapidity g p-rapidity g (-p)≠0:=by rw [rapidity_odd];linarith [positive_rapidity (g:=g) P0 Q]
  have Z:phase (2*π)=1:=by rw [show 2*π=π+π by ring,phase_add,phase_pi];norm_num
  have V:phase (2*π*(n:ℝ))=1:=by rw [mul_comm,←phase_nat_power,Z,one_pow]
  have A:phase p^L*factorSL2 g (p,-p)=1:=by
    rw [←actual_SL2_phase g G _ H (opposite_chart P) N,opposite_SL2 P0 Q,phase_nat_power,←phase_add]
    change phase (countSL2 g L p)=1
    rw [E,V]
  have B:=SL2_factor_unitary H (opposite_chart P)
  have U:phase p*phase (-p)=1:=by rw [←phase_add,add_neg_cancel];simp [phase]
  have C:phase p^L*phase (-p)^L=1:=by rw [←mul_pow,U,one_pow]
  refine ⟨A,?_,U⟩
  have F:phase p^L*factorSL2 g (p,-p)*(phase (-p)^L*factorSL2 g (-p,p))=
    (phase p^L*phase (-p)^L)*(factorSL2 g (p,-p)*factorSL2 g (-p,p)):=by ring
  rw [A,C] at F
  rw [show factorSL2 g (p,-p)*factorSL2 g (-p,p)=1 from B] at F
  change 1*(phase (-p)^L*factorSL2 g (-p,p))=1*1 at F
  simpa only [one_mul] using F

theorem unique_SL2_root {g G:ℝ}(H:|g| ≤ G)(L n:ℕ)(N:0<n)(K:capSL2 g<(L:ℝ))
    (T:2*π*(n:ℝ)<((L:ℝ)-capSL2 g)*radius G):
    ∃! p:ℝ, p∈pairChart G ∧ 0<p ∧ countSL2 g L p=2*π*(n:ℝ) ∧ rootSL2 g L p:=by
  have R:=radius_pos ((abs_nonneg g).trans H)
  have C:LipschitzOnWith ⟨capSL2 g,capSL2_nonneg g⟩ (anglePairSL2 g) (Icc 0 (radius G)):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro p P q Q
    rw [Real.dist_eq,Real.dist_eq]
    change |anglePairSL2 g p-anglePairSL2 g q| ≤ capSL2 g*|p-q|
    exact anglePairSL2_lip H (by rw [abs_of_nonneg P.1];exact P.2) (by rw [abs_of_nonneg Q.1];exact Q.2)
  have D:ContinuousOn (countSL2 g L) (Icc 0 (radius G)):=
    (continuous_const.mul continuous_id).continuousOn.add C.continuousOn
  have A:countSL2 g L 0=0:=by simp [countSL2,SL2_zero]
  have B:2*π*(n:ℝ)<countSL2 g L (radius G):=by
    have X:=anglePairSL2_lip H (show |radius G| ≤ radius G by rw [abs_of_pos R]) (show |(0:ℝ)| ≤ radius G by simpa using R.le)
    rw [SL2_zero,sub_zero,sub_zero,abs_of_pos R] at X
    have M: -capSL2 g*radius G ≤ anglePairSL2 g (radius G):=by linarith [(abs_le.mp X).1]
    unfold countSL2
    nlinarith only [T,M]
  obtain ⟨p,P,E⟩:=intermediate_value_Icc R.le D (show 2*π*(n:ℝ)∈Icc (countSL2 g L 0) (countSL2 g L (radius G)) from
    ⟨by rw [A];positivity,B.le⟩)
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
  refine ⟨p,⟨M,P0,E,SL2_true_cyclic H M P0 L n E⟩,?_⟩
  intro q Q
  exact (SL2_count_strict H L K).injOn ⟨Q.1.1.le,Q.1.2.le⟩ ⟨M.1.le,M.2.le⟩ (Q.2.2.1.trans E.symm)

#print axioms unique_SL2_root
end AdS5CFT4.Perturbative.BetheFiniteG
