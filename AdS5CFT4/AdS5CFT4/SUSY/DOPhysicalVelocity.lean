import AdS5CFT4.SUSY.DOPhysicalMarginalFlow
import AdS5CFT4.SUSY.DOBlockUniformBounds
import AdS5CFT4.SUSY.FiniteSchurEnergySpeed
/-! Explicit source-controlled velocity of the actual selected
separated ordinary conformal contribution. The two independent
terms are normalized OPE-square variation and exchanged energy
variation multiplying the genuine DO dimension derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteSchur
open BigOperators Matrix Real Blocks MarginalSpin
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

theorem actual_selected_DO_velocity_bound(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (T:ℝ→OPETensor I J K)(dT:OPETensor I J K)(t p s M D sA sB sC:ℝ)(l:ℕ){z y:ℂ}
    (LA:LegAt A t)(LB:LegAt B t)(LC:LegAt C t)
    (hp:0<p)(hs:0≤s)(hM:0≤M)(hD:0≤D)(W0:p≤lowReal (A.E t) l)(W1:lowReal (A.E t) l≤p+1)
    (Z:‖z‖<1)(Y:‖y‖<1)
    (TM:tensorSize (T t)≤M)(TD:tensorSize dT≤D)
    (HA:stateSize (A.C t *ᵥ A.v t)≤sA)(HB:stateSize (B.C t *ᵥ B.v t)≤sB)
    (HC:stateSize (C.C t *ᵥ C.v t)≤sC):
    ‖selectedDOFlow A B C T dT s l z y t‖≤
      2*M*(D+M*intervalSpeed A B C sA sB sC)*DOBlockBound p s l z y+
      M^2*(2*π^2*sA)*DOBlockSlopeBound p s l z y:=by
  have NA:normVecSq (A.v t)=1:=LA.normalized.self_of_nhds
  have NB:normVecSq (B.v t)=1:=LB.normalized.self_of_nhds
  have NC:normVecSq (C.v t)=1:=LC.normalized.self_of_nhds
  have S:=actual_leg_total_speed A B C t sA sB sC LA LB LC HA HB HC
  have P:=actual_OPE_square_velocity T dT A.v B.v C.v t NA NB NC
  have Hs:=sumHorizontalSize_nonneg A.v B.v C.v t
  have X:tensorSize (T t)*sumHorizontalSize A.v B.v C.v t≤
      M*intervalSpeed A B C sA sB sC:=mul_le_mul TM S Hs hM
  have V:|2*(star (localOPE T A.v B.v C.v t)*horizontalOPEjet T dT A.v B.v C.v t).re|≤
      2*M*(D+M*intervalSpeed A B C sA sB sC):=
    P.trans (mul_le_mul (mul_le_mul_of_nonneg_left TM (by norm_num)) (add_le_add TD X)
      (add_nonneg (tensorSize_nonneg _) (mul_nonneg (tensorSize_nonneg _) Hs)) (by positivity))
  have C0:‖localOPE T A.v B.v C.v t‖≤M:=by
    unfold localOPE
    have R:=actual_triRead_bound (T t) (A.v t) (B.v t) (C.v t)
    rw [stateSize_normalized _ NA,stateSize_normalized _ NB,stateSize_normalized _ NC,
      mul_one,mul_one,mul_one] at R
    exact R.trans TM
  have C2:Complex.normSq (localOPE T A.v B.v C.v t)≤M^2:=by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) C0 _
  have EE:|-(2*π^2)*(mixedRead (A.v t) (A.C t) (A.v t)).re|≤2*π^2*sA:=
    (actual_leg_energy_speed A t LA).trans (mul_le_mul_of_nonneg_left HA (by positivity))
  have GB:=actual_DO_block_uniform_bound p (A.E t) s l hp hs W0 W1 Z Y
  have GD:=actual_DO_block_slope_uniform_bound p (A.E t) s l hp hs W0 W1 Z Y
  have VG:|2*(star (localOPE T A.v B.v C.v t)*horizontalOPEjet T dT A.v B.v C.v t).re| *
      ‖dolanOsborn s s (A.E t:ℂ) l z y‖≤
      2*M*(D+M*intervalSpeed A B C sA sB sC)*DOBlockBound p s l z y:=
    mul_le_mul V GB (norm_nonneg _) ((abs_nonneg _).trans V)
  have EG:Complex.normSq (localOPE T A.v B.v C.v t)*
       |-(2*π^2)*(mixedRead (A.v t) (A.C t) (A.v t)).re| *
       ‖DOParameterDerivative (A.E t) s l z y‖≤M^2*(2*π^2*sA)*DOBlockSlopeBound p s l z y:=
    mul_le_mul (mul_le_mul C2 EE (abs_nonneg _) (sq_nonneg _)) GD (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans EE))
  unfold selectedDOFlow
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]
  simpa only [abs_mul] using add_le_add VG EG

#print axioms actual_selected_DO_velocity_bound
end AdS5CFT4.SUSY.FiniteSchur
