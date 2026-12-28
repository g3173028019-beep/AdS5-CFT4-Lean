import AdS5CFT4.Moduli.SphereSTUOneFrame
import AdS5CFT4.Moduli.SphereSTUOneMatter
/-! The actual round-frame Ricci tensor and canonical STU source
components in the one-charge spherical exterior, with the original
X-space constraint, are combined only after both independent jets
and contractions have been measured. The five-dimensional STU
action is the prescribed physical input, not a claim of a full
IIB truncation proof. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set STU.Ix
open scoped Topology

def sourceCoefficient(L q h r:ℝ):STU.Ix→ℝ
  | .t=> -4/3*pMeasured L (mAt L q h) q r-eMeasured L q h r/3
  | .r=> -4/3*pMeasured L (mAt L q h) q r-eMeasured L q h r/3+KK q r
  | .x _=> -4/3*pMeasured L (mAt L q h) q r+eMeasured L q h r/6

theorem actual_spherical_ricci{L q h z:ℝ}(Lp:0<L)(qp:0≤q)(hp:0<h)(hr:h<z)(i j:STU.Ix):
    ricciFrame (U L (mAt L q h) q) (V L (mAt L q h) q) (W q) z i j=
      STU.metric (U L (mAt L q h) q z) (V L (mAt L q h) q z) (W q z) i j*
      exp (-2*V L (mAt L q h) q z)*sourceCoefficient L q h z i:=by
  let m:=mAt L q h
  have zp:=hp.trans hr
  have fp:=exterior_positive Lp hp hr qp
  have N:∀ᶠ s in 𝓝 z,HasDerivAt (U L m q) (U1 L m q s) s ∧
      HasDerivAt (V L m q) (V1 L m q s) s ∧
      HasDerivAt (W q) (W1 q s) s:=
    (eventually_gt_nhds hr).mono (fun s hs=>⟨U_jet qp (hp.trans hs) (exterior_positive Lp hp hs qp),
      V_jet qp (hp.trans hs) (exterior_positive Lp hp hs qp),W_jet qp (hp.trans hs)⟩)
  have u:=U_jet qp zp fp
  have v:=V_jet qp zp fp
  have w:=W_jet qp zp
  rw [actual_round_correction u v w,STU.actual_Ricci N u v w (U1_jet qp zp fp) (V1_jet qp zp fp) (W1_jet qp zp),STU.normalized_Ricci]
  have T:=temp_equation Lp qp zp fp
  have D:=radial_equation_diff Lp qp zp fp
  have S:=spatial_equation Lp qp zp fp
  have P:=measured_P Lp qp zp fp
  have E:=measured_E Lp qp hp hr
  have H:=true_log_metric (L:=L) (m:=m) qp zp fp
  have P2:exp (-2*V L m q z)*exp (2*W q z)=z^2*f L m q z:=by
    rw [show -2*V L m q z= -(2*V L m q z) by ring,exp_neg,H.2.1,H.2.2]
    unfold radialCoeff radiusSq
    field_simp [(R_pos q z).ne',fp.ne'] <;>ring
  have RT:sourceCoefficient L q h z t=tempR L m q z:=by
    unfold sourceCoefficient
    rw [P,E,T]
  have RR:sourceCoefficient L q h z STU.Ix.r=radR L m q z:=by
    unfold sourceCoefficient
    rw [P,E,←T]
    linarith
  have RS(k:Fin 3):sourceCoefficient L q h z (x k)=spatR L m q z:=by
    unfold sourceCoefficient
    rw [P,E,S]
  have P2':exp (-2*V L (mAt L q h) q z)*exp (2*W q z)=z^2*f L (mAt L q h) q z:=P2
  dsimp only [m]
  cases i <;>cases j
  all_goals simp only [roundCorrection,STU.metric,RT,RR,RS,zero_mul,mul_zero,add_zero,zero_add]
  all_goals try (simp only [tempR,radR];ring;done)
  rename_i i j
  by_cases I:i=j
  · rw [if_pos I,if_pos I]
    unfold spatR
    dsimp only [m]
    have P3:exp (2*W q z)*exp (-2*V L (mAt L q h) q z)=z^2*f L (mAt L q h) q z:=by rw [mul_comm];exact P2'
    rw [P2',P3]
    field_simp [zp.ne',fp.ne'] <;>ring
  · simp [I]

/-- All three scalar-force projections in the canonical constrained
log coordinates, with the true volume-weighted divergence. -/
theorem actual_scalar_radial_system{L q h z:ℝ}(Lp:0<L)(qp:0≤q)(hp:0<h)(hr:h<z)(i:Fin 3):
    radialCoeff L (mAt L q h) q z*scalarDiv L (mAt L q h) q z i=
    (if i=0 then 2/3 else -1/3)*eMeasured L q h z+
    (if i=0 then 8/3 else -4/3)*(H q z-1)/(L^2*f L (mAt L q h) q z):=by
  rw [measured_scalar_divergence qp (hp.trans hr) (exterior_positive Lp hp hr qp),measured_E Lp qp hp hr]
  by_cases I:i=0
  · simp [I]
    linear_combination first_scalar_log_equation Lp qp (hp.trans hr) (exterior_positive Lp hp hr qp)
  · simp [I]
    linear_combination other_scalar_log_equations Lp qp (hp.trans hr) (exterior_positive Lp hp hr qp)

#print axioms actual_spherical_ricci
#print axioms actual_scalar_radial_system
end AdS5CFT4.Moduli.SphereSTUOne
