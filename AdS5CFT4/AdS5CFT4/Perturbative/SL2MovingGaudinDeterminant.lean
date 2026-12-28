import AdS5CFT4.Perturbative.SL2FiniteGJetContinuity
import AdS5CFT4.Perturbative.SL2FiniteGRapidityGaudin
import AdS5CFT4.Perturbative.DefectTransferFiniteGContinuity

/-! True rapidity-space (not momentum-space) SL2 Gaudin determinant
on a moving physical branch. Its sign and continuity follow from
actual local slope and the actual full BES count. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set BES MagnonRep

def sl2Det(g p:ℝ)(L:ℕ):ℝ:=(L:ℝ)*((L:ℝ)+deriv (anglePairSL2 g) p)/(uSlope g p)^2

theorem branch_sin_ne(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)(g:ℝ)(Hg:g∈Icc (-G) G):
    sin (branch g/2)≠0:=by
  have R:branch g≤1:=(le_abs_self _).trans ((pairChart_closed_bound (P g Hg).2).trans (radius_le_one G0))
  exact (sin_pos_of_pos_of_lt_pi (by linarith [(P g Hg).1]) (by linarith [Real.pi_gt_three])).ne'

theorem slope_branch_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G):
    ContinuousOn (fun g=>uSlope g (branch g)) (Icc (-G) G):=by
  have J:ContinuousOn (fun g:ℝ=>(g,branch g)) (Icc (-G) G):=(continuous_id.continuousOn).prodMk C
  have E:Continuous (fun z:ℝ×ℝ=>energy z.1 z.2):=joint_energy_smooth.continuous
  have E':ContinuousOn ((fun z:ℝ×ℝ=>energy z.1 z.2) ∘ (fun g:ℝ=>(g,branch g))) (Icc (-G) G):=E.comp_continuousOn J
  have A:ContinuousOn (fun g=>energy g (branch g)) (Icc (-G) G):=E'
  have B:=Real.continuous_sin.comp_continuousOn (C.div_const 2)
  unfold uSlope
  have U:ContinuousOn (fun g:ℝ=>1+16*g^2*Real.sin (branch g/2)^4) (Icc (-G) G):=
    continuousOn_const.add (((continuous_id.continuousOn.pow 2).const_mul 16).mul (B.pow 4))
  exact U.neg.div ((A.const_mul 4).mul (B.pow 2)) (fun g Hg=>by
    change 4*energy g (branch g)*sin (branch g/2)^2≠0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (energy_pos _ _).ne') (pow_ne_zero _ (branch_sin_ne G G0 branch P g Hg)))

theorem actual_SL2_det_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)(L:ℕ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G):
    ContinuousOn (fun g=>sl2Det g (branch g) L) (Icc (-G) G):=by
  unfold sl2Det
  exact ((SL2_branch_gaudin_cont G G0 L branch C (fun g Hg=>(P g Hg).2)).const_mul (L:ℝ)).div
    ((slope_branch_cont G G0 branch C P).pow 2) (fun g Hg=>by
      exact pow_ne_zero _ (uSlope_negative g (branch g) (branch_sin_ne G G0 branch P g Hg)).ne)

theorem actual_SL2_det_positive(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)(L:ℕ)
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)(K:capSL2 G<(L:ℝ))
    (g:ℝ)(Hg:g∈Icc (-G) G):
    0<sl2Det g (branch g) L:=by
  have S:=branch_sin_ne G G0 branch P g Hg
  have T:sin ((-branch g)/2)≠0:=by rw [show -branch g/2= -(branch g/2) by ring,sin_neg];exact neg_ne_zero.mpr S
  obtain ⟨A,B⟩:=SL2_rapidity_gaudin (abs_le.mpr Hg) (P g Hg).2 (P g Hg).1 L
    ((capSL2_uniform (abs_le.mpr Hg)).trans_lt K) S T
  rw [A] at B
  exact B

#print axioms actual_SL2_det_cont
#print axioms actual_SL2_det_positive
end AdS5CFT4.Perturbative.BetheFiniteG
