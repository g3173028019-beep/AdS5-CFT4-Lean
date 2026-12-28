import AdS5CFT4.Perturbative.BESPhysicalJointPairContinuity
import AdS5CFT4.Perturbative.DefectTransferFiniteGContinuity
import AdS5CFT4.Perturbative.SL2FiniteGHexagonSource
import AdS5CFT4.Perturbative.SL2FiniteGJetContinuity

/-! Physical SL2 regularized h and its conjugate-order factor on the
same moving integer-mode state. All variables are the actual exterior
inverse momentum variables and the actual complete BES phase. No
claim of exact finite-volume hexagon production. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex Set BES MagnonRep

theorem physical_phase_cont:Continuous phase:=by unfold phase;fun_prop

theorem actual_branch_theta_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))(P:∀g∈Icc (-G) G,branch g∈pairChart G):
    ContinuousOn (fun g=>theta g (branch g) (-branch g)) (Icc (-G) G):=by
  have J:ContinuousOn (fun g:ℝ=>(g,branch g)) (Icc (-G) G):=(continuous_id.continuousOn).prodMk C
  have M:MapsTo (fun g:ℝ=>(g,branch g)) (Icc (-G) G) (Icc (-G) G ×ˢ pairChart G):=fun g Hg=>⟨Hg,P g Hg⟩
  have A:ContinuousOn ((fun z:ℝ×ℝ=>theta z.1 z.2 (-z.2)) ∘ (fun g=>(g,branch g))) (Icc (-G) G):=
    (theta_joint_pair_cont G G0).comp J M
  exact A

theorem branch_amplitude_cont(G:ℝ)(branch:ℝ→ℝ)(C:ContinuousOn branch (Icc (-G) G)):
    ContinuousOn (fun g=>amplitude g (branch g)) (Icc (-G) G):=by
  have J:ContinuousOn (fun g:ℝ=>(g,branch g)) (Icc (-G) G):=(continuous_id.continuousOn).prodMk C
  have E:Continuous (fun z:ℝ×ℝ=>energy z.1 z.2):=joint_energy_smooth.continuous
  have A:ContinuousOn ((fun z:ℝ×ℝ=>energy z.1 z.2) ∘ (fun g:ℝ=>(g,branch g))) (Icc (-G) G):=E.comp_continuousOn J
  have B:ContinuousOn (fun g=>energy g (branch g)) (Icc (-G) G):=A
  unfold amplitude ρ
  exact continuous_id.continuousOn.mul (((Real.continuous_sin.comp_continuousOn (C.div_const 2)).const_mul 4).div
    (continuousOn_const.add B) (fun g _=>by change 1+energy g (branch g)≠0;linarith [energy_ge_one g (branch g)]))

theorem branch_invP_cont(G:ℝ)(branch:ℝ→ℝ)(C:ContinuousOn branch (Icc (-G) G)):
    ContinuousOn (fun g=>invPlus g (branch g)) (Icc (-G) G):=by
  change ContinuousOn (fun g=>(amplitude g (branch g):ℂ)*phase (-(branch g/2))) (Icc (-G) G)
  exact (Complex.continuous_ofReal.comp_continuousOn (branch_amplitude_cont G branch C)).mul
    (physical_phase_cont.comp_continuousOn (C.div_const 2).neg)

theorem branch_invM_cont(G:ℝ)(branch:ℝ→ℝ)(C:ContinuousOn branch (Icc (-G) G)):
    ContinuousOn (fun g=>invMinus g (branch g)) (Icc (-G) G):=by
  change ContinuousOn (fun g=>(amplitude g (branch g):ℂ)*phase (branch g/2)) (Icc (-G) G)
  exact (Complex.continuous_ofReal.comp_continuousOn (branch_amplitude_cont G branch C)).mul
    (physical_phase_cont.comp_continuousOn (C.div_const 2))

theorem h_physical_branch_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G):
    ContinuousOn (fun g=>hMom g (branch g,-branch g)) (Icc (-G) G):=by
  have A:=branch_invP_cont G branch C
  have B:=branch_invM_cont G branch C
  have N:ContinuousOn (fun g=>-branch g) (Icc (-G) G):=C.neg
  have A' :=branch_invP_cont G (fun g=>-branch g) N
  have B' :=branch_invM_cont G (fun g=>-branch g) N
  have T:=actual_branch_theta_cont G G0 branch C (fun g Hg=>(P g Hg).2)
  have U:=DefectTransfer.physical_branch_rapidity_cont G G0 branch C P
  have V:ContinuousOn (fun g=>(rapidity g (branch g)-rapidity g (-branch g):ℂ)) (Icc (-G) G):=by
    simp only [rapidity_odd,←Complex.ofReal_neg,←Complex.ofReal_sub]
    exact Complex.continuous_ofReal.comp_continuousOn (U.sub U.neg)
  have Wc:ContinuousOn (fun g=>W g (branch g,-branch g)) (Icc (-G) G):=by
    simp_rw [actual_W]
    exact continuousOn_const.sub (B.mul A')
  have Zc:ContinuousOn (fun g=>sameZ g (branch g,-branch g)) (Icc (-G) G):=
    (continuousOn_const.sub (B.mul B')).mul (continuousOn_const.sub (A.mul A'))
  have R:ContinuousOn (fun g=>((rapidity g (branch g)-rapidity g (-branch g):ℝ):ℂ)/(((rapidity g (branch g)-rapidity g (-branch g):ℝ):ℂ)-I)) (Icc (-G) G):=by
    push_cast
    exact V.div (V.sub continuousOn_const) (fun g _=>by rw [←Complex.ofReal_sub];exact rational_no_pole _)
  have D:ContinuousOn (fun g=>sameZ g (branch g,-branch g)*phase (theta g (branch g) (-branch g))) (Icc (-G) G):=
    Zc.mul (physical_phase_cont.comp_continuousOn T)
  unfold hMom
  exact (R.mul (Wc.pow 2)).div D (fun g Hg=>by
    have H:|g|≤G:=abs_le.mpr Hg
    exact mul_ne_zero (sameZ_ne H (opposite_chart (P g Hg).2)) (Complex.exp_ne_zero _))

theorem h_branch_nonzero(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)(g:ℝ)(Hg:g∈Icc (-G) G):
    hMom g (branch g,-branch g)≠0:=by
  have H:|g|≤G:=abs_le.mpr Hg
  have Z:=opposite_chart (P g Hg).2
  have U:=DefectTransfer.branch_u_pos G G0 branch P g Hg
  have N:rapidity g (branch g)-rapidity g (-branch g)≠0:=by rw [rapidity_odd];linarith
  unfold hMom
  exact div_ne_zero (mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr N) (rational_no_pole _))
    (pow_ne_zero 2 (W_ne H Z))) (mul_ne_zero (sameZ_ne H Z) (Complex.exp_ne_zero _))

#print axioms h_physical_branch_cont
#print axioms h_branch_nonzero
end AdS5CFT4.Perturbative.BetheFiniteG
