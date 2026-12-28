import AdS5CFT4.SUSY.DOPhysicalVelocity
/-! Quantitative finite-coupling variation of the actual
selected separated long-primary ordinary conformal block
contribution, not just its derivative or coefficient alone.
The interval lies inside the genuine common state chart and
a compact long exchanged-weight chamber. All source and
tensor norms are in the measured physical finite packet. -/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteSchur
open Real Complex Set Matrix Blocks MarginalSpin
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

theorem actual_selected_DO_finite_variation(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (T dT:ℝ→OPETensor I J K)(a b p s M D sA sB sC:ℝ)(l:ℕ){z y:ℂ}
    (hab:a≤b)(hp:0<p)(hs:0≤s)(hM:0≤M)(hD:0≤D)
    (Z0:z≠0)(Y0:y≠0)(Z:‖z‖<1)(Y:‖y‖<1)
    (LA:∀t∈Icc a b,LegAt A t)(LB:∀t∈Icc a b,LegAt B t)(LC:∀t∈Icc a b,LegAt C t)
    (DT:∀t∈Icc a b,∀i j k,HasDerivAt (fun u=>T u i j k) (dT t i j k) t)
    (W0:∀t∈Icc a b,p≤lowReal (A.E t) l)(W1:∀t∈Icc a b,lowReal (A.E t) l≤p+1)
    (TM:∀t∈Icc a b,tensorSize (T t)≤M)(TD:∀t∈Icc a b,tensorSize (dT t)≤D)
    (HA:∀t∈Icc a b,stateSize (A.C t *ᵥ A.v t)≤sA)
    (HB:∀t∈Icc a b,stateSize (B.C t *ᵥ B.v t)≤sB)
    (HC:∀t∈Icc a b,stateSize (C.C t *ᵥ C.v t)≤sC):
    ‖selectedDOContribution A B C T s l z y b-selectedDOContribution A B C T s l z y a‖≤
      (2*M*(D+M*intervalSpeed A B C sA sB sC)*DOBlockBound p s l z y+
       M^2*(2*π^2*sA)*DOBlockSlopeBound p s l z y)*(b-a):=by
  let F:=selectedDOContribution A B C T s l z y
  let V:=fun t=>selectedDOFlow A B C T (dT t) s l z y t
  have dF(t:ℝ)(ht:t∈Icc a b):HasDerivWithinAt F (V t) (Icc a b) t:=by
    have H:(l:ℝ)+2<A.E t:=by
      have Q:=W0 t ht
      unfold lowReal at Q
      linarith
    exact (actual_selected_DO_marginal_flow A B C T (dT t) s t l (LA t ht) (LB t ht)
      (LC t ht) (DT t ht) H hs Z0 Y0 Z Y).hasDerivWithinAt
  have K(t:ℝ)(ht:t∈Ico a b):‖V t‖≤
      2*M*(D+M*intervalSpeed A B C sA sB sC)*DOBlockBound p s l z y+
       M^2*(2*π^2*sA)*DOBlockSlopeBound p s l z y:=by
    have h:Ico a b⊆Icc a b:=Ico_subset_Icc_self
    have H:=h ht
    exact actual_selected_DO_velocity_bound A B C T (dT t) t p s M D sA sB sC l
      (LA t H) (LB t H) (LC t H) hp hs hM hD (W0 t H) (W1 t H) Z Y
      (TM t H) (TD t H) (HA t H) (HB t H) (HC t H)
  exact norm_image_sub_le_of_norm_deriv_le_segment' dF K b (right_mem_Icc.mpr hab)

#print axioms actual_selected_DO_finite_variation
end AdS5CFT4.SUSY.FiniteSchur
