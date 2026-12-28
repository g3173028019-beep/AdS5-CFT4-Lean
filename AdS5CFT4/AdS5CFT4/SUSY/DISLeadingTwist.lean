import AdS5CFT4.SUSY.DISPositiveMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Source-level Nachtmann inequalities from actual positive forward
DIS measurements. Q=−q²>0 is the spacelike virtuality. The nonvanishing
leading spin-projected OPE asymptotic (1212.4103v2 (2.8)) is an explicit
physical input, including the needed dispersion/Regge/trace separation.
It is not inferred from a subtracted supersymmetric crossing channel. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Filter MeasureTheory
open scoped Topology

structure ForwardRead where
  density:ℝ→ℝ→ℝ
  baseSpin:ℕ
  base_pos:0<baseSpin
  base_even:Even baseSpin
  optical:∀Q>0,∀ᵐ x ∂bjorkenMeasure,0≤density Q x
  integrable_base:∀Q>0,Integrable (weightedDensity (density Q) baseSpin) bjorkenMeasure

def ForwardRead.read(D:ForwardRead)(n:ℕ)(Q:ℝ):ℝ:=
  rawMoment (D.density Q) (D.baseSpin+2*n)

lemma actual_forward_nonneg(D:ForwardRead)(Q:ℝ)(Q0:0<Q)(n:ℕ):0≤D.read n Q:=by
  unfold ForwardRead.read
  rw [←actual_DIS_moment_read _ _ _ D.base_pos]
  exact actual_DIS_moment_nonneg _ (actual_DIS_density_nonneg _ _ (D.optical Q Q0)) n

lemma actual_forward_decreasing(D:ForwardRead)(Q:ℝ)(Q0:0<Q)(n:ℕ):
    D.read (n+1) Q≤D.read n Q:=by
  unfold ForwardRead.read
  rw [←actual_DIS_moment_read _ _ _ D.base_pos,←actual_DIS_moment_read _ _ _ D.base_pos]
  exact actual_DIS_moment_decrease _ (D.integrable_base Q Q0) (actual_DIS_density_nonneg _ _ (D.optical Q Q0)) n

lemma actual_forward_logconvex(D:ForwardRead)(Q:ℝ)(Q0:0<Q)(n:ℕ):
    (D.read (n+1) Q)^2≤D.read n Q*D.read (n+2) Q:=by
  unfold ForwardRead.read
  rw [←actual_DIS_moment_read _ _ _ D.base_pos,←actual_DIS_moment_read _ _ _ D.base_pos,
    ←actual_DIS_moment_read _ _ _ D.base_pos]
  exact actual_DIS_moment_logconvex _ (D.integrable_base Q Q0) (actual_DIS_density_nonneg _ _ (D.optical Q Q0)) n

structure LeadingRead(D:ForwardRead) where
  dimExt:ℝ
  spacetimeDim:ℝ
  tau:ℕ→ℝ
  coefficient:ℕ→ℝ
  nonzero:∀n,coefficient n≠0
  asymptotic:∀n,Tendsto (fun Q:ℝ=>Q^(tau n/2+spacetimeDim/2-dimExt)*D.read n Q)
    atTop (𝓝 (coefficient n))

def LeadingRead.exponent{D:ForwardRead}(L:LeadingRead D)(n:ℕ):ℝ:=
  L.tau n/2+L.spacetimeDim/2-L.dimExt

theorem actual_leading_DIS_sign(D:ForwardRead)(L:LeadingRead D)(n:ℕ):0<L.coefficient n:=by
  have E:∀ᶠ Q:ℝ in atTop,0≤Q^(L.exponent n)*D.read n Q:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with Q Q0
    exact mul_nonneg (rpow_nonneg Q0.le _) (actual_forward_nonneg D Q Q0 n)
  have P:0≤L.coefficient n:=le_of_tendsto_of_tendsto tendsto_const_nhds (L.asymptotic n) E
  exact lt_of_le_of_ne P (Ne.symm (L.nonzero n))

theorem actual_DIS_nachtmann_adjacent(D:ForwardRead)(L:LeadingRead D)(n:ℕ):
    L.tau n≤L.tau (n+1):=by
  by_contra! H
  have B:L.exponent (n+1)<L.exponent n:=by unfold LeadingRead.exponent;linarith
  have F:Tendsto (fun Q:ℝ=>Q^(L.exponent (n+1)-L.exponent n)) atTop (𝓝 0):=by
    simpa only [show L.exponent (n+1)-L.exponent n= -(L.exponent n-L.exponent (n+1)) by ring] using
      tendsto_rpow_neg_atTop (sub_pos.mpr B)
  have J:=F.mul (L.asymptotic n)
  simp only [zero_mul] at J
  have E:∀ᶠ Q:ℝ in atTop,Q^(L.exponent (n+1))*D.read (n+1) Q≤
      Q^(L.exponent (n+1)-L.exponent n)*(Q^(L.exponent n)*D.read n Q):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with Q Q0
    calc
      _≤Q^(L.exponent (n+1))*D.read n Q:=mul_le_mul_of_nonneg_left
        (actual_forward_decreasing D Q Q0 n) (rpow_nonneg Q0.le _)
      _=_:=by
        rw [←mul_assoc,←rpow_add Q0]
        congr 2
        ring
  have P:L.coefficient (n+1)≤0:=le_of_tendsto_of_tendsto (L.asymptotic (n+1)) J E
  exact (not_le.mpr (actual_leading_DIS_sign D L (n+1))) P

theorem actual_DIS_nachtmann_curvature(D:ForwardRead)(L:LeadingRead D)(n:ℕ):
    L.tau (n+2)-L.tau (n+1)≤L.tau (n+1)-L.tau n:=by
  by_contra! H
  let a:=L.exponent n
  let b:=L.exponent (n+1)
  let c:=L.exponent (n+2)
  have K:0<a+c-2*b:=by dsimp [a,b,c,LeadingRead.exponent];linarith
  have F:Tendsto (fun Q:ℝ=>Q^(2*b-a-c)) atTop (𝓝 0):=by
    simpa only [show 2*b-a-c= -(a+c-2*b) by ring] using tendsto_rpow_neg_atTop K
  have J:=F.mul ((L.asymptotic n).mul (L.asymptotic (n+2)))
  simp only [zero_mul] at J
  have A:∀ᶠ Q:ℝ in atTop,(Q^b*D.read (n+1) Q)^2≤
      Q^(2*b-a-c)*((Q^a*D.read n Q)*(Q^c*D.read (n+2) Q)):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with Q Q0
    have E:Q^(2*b)=Q^b*Q^b:=by rw [←rpow_add Q0];congr 1;ring
    have R:Q^(2*b-a-c)*Q^a*Q^c=Q^(2*b):=by
      rw [←rpow_add Q0,←rpow_add Q0]
      congr 1;ring
    calc
      _=Q^(2*b)*(D.read (n+1) Q)^2:=by rw [E];ring
      _≤Q^(2*b)*(D.read n Q*D.read (n+2) Q):=
        mul_le_mul_of_nonneg_left (actual_forward_logconvex D Q Q0 n) (rpow_nonneg Q0.le _)
      _=_:=by
        rw [←R]
        ring
  have P:(L.coefficient (n+1))^2≤0:=le_of_tendsto_of_tendsto ((L.asymptotic (n+1)).pow 2) J A
  exact (not_le.mpr (sq_pos_of_pos (actual_leading_DIS_sign D L (n+1)))) P

#print axioms actual_leading_DIS_sign
#print axioms actual_DIS_nachtmann_adjacent
#print axioms actual_DIS_nachtmann_curvature
end AdS5CFT4.SUSY.DIS
