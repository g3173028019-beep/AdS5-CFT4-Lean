import AdS5CFT4.SUSY.FiniteSchurMarginalLeg
import AdS5CFT4.SUSY.FiniteSchurOPEVelocity
import Mathlib.Analysis.Calculus.MeanValue
/-! Finite positive normalized OPE-square variation over a
genuine real marginal segment within the common physical
isolated-packet chart. Bound uses measured physical source
norms and true spectral gaps, with direct tensor insertion
retained. It is not a truncation-error theorem for all SYM. -/
noncomputable section
open BigOperators Matrix Filter Set Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def intervalSpeed(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)(sA sB sC:ℝ):ℝ:=
  (16*π^2/(3*A.g))*sA+(16*π^2/(3*B.g))*sB+(16*π^2/(3*C.g))*sC

theorem actual_leg_total_speed(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (t sA sB sC:ℝ)(a:LegAt A t)(b:LegAt B t)(c:LegAt C t)
    (HA:stateSize (A.C t *ᵥ A.v t)≤sA)(HB:stateSize (B.C t *ᵥ B.v t)≤sB)
    (HC:stateSize (C.C t *ᵥ C.v t)≤sC):
    sumHorizontalSize A.v B.v C.v t≤ intervalSpeed A B C sA sB sC:=by
  have hp:=a.gpos
  have hq:=b.gpos
  have hr:=c.gpos
  have L:stateSize (horizontalVec A.v t)≤(16*π^2/(3*A.g))*sA:=
    (actual_leg_speed A t a).trans (mul_le_mul_of_nonneg_left HA (by positivity))
  have M:stateSize (horizontalVec B.v t)≤(16*π^2/(3*B.g))*sB:=
    (actual_leg_speed B t b).trans (mul_le_mul_of_nonneg_left HB (by positivity))
  have N:stateSize (horizontalVec C.v t)≤(16*π^2/(3*C.g))*sC:=
    (actual_leg_speed C t c).trans (mul_le_mul_of_nonneg_left HC (by positivity))
  exact add_le_add (add_le_add L M) N

theorem actual_finite_marginal_OPE_variation(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (T dT:ℝ→OPETensor I J K)(a b M D sA sB sC:ℝ)(hab:a≤b)(hM:0≤M)(hD:0≤D)
    (LA:∀t∈Icc a b,LegAt A t)(LB:∀t∈Icc a b,LegAt B t)(LC:∀t∈Icc a b,LegAt C t)
    (DT:∀t∈Icc a b,∀i j k,HasDerivAt (fun s=>T s i j k) (dT t i j k) t)
    (TM:∀t∈Icc a b,tensorSize (T t)≤M)(TD:∀t∈Icc a b,tensorSize (dT t)≤D)
    (HA:∀t∈Icc a b,stateSize (A.C t *ᵥ A.v t)≤sA)
    (HB:∀t∈Icc a b,stateSize (B.C t *ᵥ B.v t)≤sB)
    (HC:∀t∈Icc a b,stateSize (C.C t *ᵥ C.v t)≤sC):
    |Complex.normSq (localOPE T A.v B.v C.v b)-Complex.normSq (localOPE T A.v B.v C.v a)|≤
      2*M*(D+M*intervalSpeed A B C sA sB sC)*(b-a):=by
  let F:=fun t=>Complex.normSq (localOPE T A.v B.v C.v t)
  let DF:=fun t=>2*(star (localOPE T A.v B.v C.v t)*horizontalOPEjet T (dT t) A.v B.v C.v t).re
  have dF(t:ℝ)(ht:t∈Icc a b):HasDerivWithinAt F (DF t) (Icc a b) t:=
    (actual_physical_OPE_flow T (dT t) A.v B.v C.v t (DT t ht) (LA t ht).state
      (LB t ht).state (LC t ht).state (LA t ht).normalized (LB t ht).normalized (LC t ht).normalized).hasDerivWithinAt
  have bound(t:ℝ)(ht:t∈Ico a b):‖DF t‖≤2*M*(D+M*intervalSpeed A B C sA sB sC):=by
    have h:Ico a b ⊆ Icc a b:=Ico_subset_Icc_self
    have h':t∈Icc a b:=h ht
    have S:=actual_leg_total_speed A B C t sA sB sC (LA t h') (LB t h') (LC t h')
      (HA t h') (HB t h') (HC t h')
    have P:=actual_OPE_square_velocity T (dT t) A.v B.v C.v t
      (LA t h').normalized.self_of_nhds (LB t h').normalized.self_of_nhds
      (LC t h').normalized.self_of_nhds
    have Hs:=sumHorizontalSize_nonneg A.v B.v C.v t
    have Hs':0≤ intervalSpeed A B C sA sB sC:=Hs.trans S
    have X:tensorSize (T t)*sumHorizontalSize A.v B.v C.v t≤
        M*intervalSpeed A B C sA sB sC:=mul_le_mul (TM t h') S Hs hM
    have Y:tensorSize (dT t)+tensorSize (T t)*sumHorizontalSize A.v B.v C.v t≤
        D+M*intervalSpeed A B C sA sB sC:=add_le_add (TD t h') X
    have Ypos:0≤tensorSize (dT t)+tensorSize (T t)*sumHorizontalSize A.v B.v C.v t:=
      add_nonneg (tensorSize_nonneg _) (mul_nonneg (tensorSize_nonneg _) Hs)
    rw [Real.norm_eq_abs]
    exact P.trans (mul_le_mul (mul_le_mul_of_nonneg_left (TM t h') (by norm_num)) Y Ypos (by positivity))
  have K:=norm_image_sub_le_of_norm_deriv_le_segment' dF bound b (right_mem_Icc.mpr hab)
  simpa only [F,Real.norm_eq_abs] using K

#print axioms actual_finite_marginal_OPE_variation
end AdS5CFT4.SUSY.FiniteSchur
