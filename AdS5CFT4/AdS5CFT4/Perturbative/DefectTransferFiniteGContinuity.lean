import AdS5CFT4.Perturbative.BETHEFiniteGGaudinContinuity
import AdS5CFT4.Perturbative.DefectTransferFiniteGEven

/-! The same genuine integer-mode SU2 state has a continuously
varying positive rational part of the proposed all-g asymptotic
D3–D5 defect one-point formula. This endpoint includes the true
momentum dependence of the full paired Gaudin; the unknown exact
finite-volume and flux contributions are not included. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real Set BetheFiniteG MagnonRep BES

def readout(k n:ℕ)(g p:ℝ):ℝ:=
  realEvenTransfer k n g (rapidity g p)*Real.sqrt (Qratio (rapidity g p^2) k)*
    Real.sqrt (((2*n:ℕ):ℝ)/(((2*n:ℕ):ℝ)-deriv (scatteringAngle g) p))

theorem physical_branch_rapidity_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G):
    ContinuousOn (fun g=>rapidity g (branch g)) (Icc (-G) G):=by
  have J:ContinuousOn (fun g:ℝ=>(g,branch g)) (Icc (-G) G):=(continuous_id.continuousOn).prodMk C
  have E:Continuous (fun z:ℝ×ℝ=>energy z.1 z.2):=joint_energy_smooth.continuous
  have E':ContinuousOn ((fun z:ℝ×ℝ=>energy z.1 z.2) ∘ (fun g:ℝ=>(g,branch g))) (Icc (-G) G):=E.comp_continuousOn J
  have A:ContinuousOn (fun g=>energy g (branch g)) (Icc (-G) G):=E'
  have B:=Real.continuous_sin.comp_continuousOn (C.div_const 2)
  have D:=Real.continuous_cos.comp_continuousOn (C.div_const 2)
  unfold rapidity
  exact (A.mul D).div (B.const_mul 2) (fun g Hg=>by
    have R:branch g≤1:=(le_abs_self _).trans ((pairChart_closed_bound (P g Hg).2).trans (radius_le_one G0))
    have X:0<Real.sin (branch g/2):=sin_pos_of_pos_of_lt_pi (by linarith [(P g Hg).1]) (by linarith [Real.pi_gt_three])
    change 2*Real.sin (branch g/2)≠0
    exact mul_ne_zero (by norm_num) X.ne')

theorem branch_u_pos(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)(g:ℝ)(Hg:g∈Icc (-G) G):
    0<rapidity g (branch g):=
  positive_rapidity (P g Hg).1 ((le_abs_self _).trans ((pairChart_closed_bound (P g Hg).2).trans (radius_le_one G0)))

theorem term_readout_cont(G:ℝ)(branch:ℝ→ℝ)(k n j:ℕ)
    (U:ContinuousOn (fun g=>rapidity g (branch g)) (Icc (-G) G))
    (V:∀g∈Icc (-G) G,0<rapidity g (branch g)):
    ContinuousOn (fun g=>realEvenTerm k n g (rapidity g (branch g)) j) (Icc (-G) G):=by
  have A:Continuous (fun g:ℝ=>rad (g^2) (aSite k j)):=by unfold rad;fun_prop
  unfold realEvenTerm
  apply ((A.continuousOn.pow (2*n)).mul ((U.pow 2 |>.add continuousOn_const).pow 2)).div
    (((U.pow 2).add continuousOn_const).mul ((U.pow 2).add continuousOn_const))
  intro g Hg
  have T:0<rapidity g (branch g)^2:=sq_pos_of_ne_zero (V g Hg).ne'
  change (rapidity g (branch g)^2+(aSite k j-1/2)^2)*(rapidity g (branch g)^2+(aSite k j+1/2)^2)≠0
  exact ne_of_gt (by positivity)

theorem readout_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)(k n:ℕ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)
    (L:totalCap G<((2*n:ℕ):ℝ)):
    ContinuousOn (fun g=>readout k n g (branch g)) (Icc (-G) G):=by
  have U:=physical_branch_rapidity_cont G G0 branch C P
  have V:=branch_u_pos G G0 branch P
  have A:ContinuousOn (fun g=>realEvenTransfer k n g (rapidity g (branch g))) (Icc (-G) G):=by
    unfold realEvenTransfer
    exact continuousOn_finsetSum _ (fun j _=>term_readout_cont G branch k n j U V)
  have B:ContinuousOn (fun g=>Qratio (rapidity g (branch g)^2) k) (Icc (-G) G):=by
    unfold Qratio
    apply (((U.pow 2).add continuousOn_const).mul (U.pow 2)).div (((U.pow 2).add continuousOn_const).pow 2)
    intro g Hg
    have T:0<rapidity g (branch g)^2:=sq_pos_of_ne_zero (V g Hg).ne'
    change (rapidity g (branch g)^2+(k:ℝ)^2/4)^2≠0
    exact ne_of_gt (by positivity)
  unfold readout
  exact (A.mul (Real.continuous_sqrt.comp_continuousOn B)).mul
    (Real.continuous_sqrt.comp_continuousOn (SU2_gaudin_ratio_cont G G0 (2*n) branch C (fun g Hg=>(P g Hg).2) L))

theorem actual_defect_rational_cont(G:ℝ)(G0:0≤G)(k n:ℕ)(K:0<k)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)
    (L:totalCap G<((2*n:ℕ):ℝ)):
    ∃ r:ℝ→ℝ,ContinuousOn r (Icc (-G) G) ∧
      ∀g∈Icc (-G) G,0<g→∀(S:sin (branch g/2)≠0)(T:sin (-branch g/2)≠0),
        0<r g ∧ finiteGRational k n g (branch g) S T=(r g:ℂ):=by
  refine ⟨fun g=>readout k n g (branch g),readout_cont G G0 branch k n C P L,?_⟩
  intro g Hg Gp S T
  have A:=actual_paired_positive_ratio (abs_le.mpr Hg) (P g Hg).2 (P g Hg).1 (2*n)
    ((totalCap_uniform (abs_le.mpr Hg)).trans_lt L) S T
  have U:=branch_u_pos G G0 branch P g Hg
  have F:finiteGRational k n g (branch g) S T=(readout k n g (branch g):ℂ):=by
    unfold finiteGRational readout
    rw [literal_even_transfer k n g _ Gp,A.1]
    push_cast
    rfl
  refine ⟨?_,F⟩
  change 0<readout k n g (branch g)
  unfold readout
  rw [←A.1]
  exact mul_pos (mul_pos (real_transfer_positive k n K g _ Gp U.ne') (positive_Qfactor k _ U.ne')) (Real.sqrt_pos.mpr A.2)

#print axioms readout_cont
#print axioms actual_defect_rational_cont
end AdS5CFT4.Perturbative.DefectTransfer
