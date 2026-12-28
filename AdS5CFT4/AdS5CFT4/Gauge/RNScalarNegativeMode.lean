import AdS5CFT4.Gauge.RNScalar20PrimeMass
import AdS5CFT4.Gauge.RNScalarEqualSTU
import AdS5CFT4.Gauge.RNScalarCompactC1
/-! Final selected top-down 20′ result: the original charged scalar
quadratic static form on the actual extremal equal-STU/RN5
background has a negative C¹ compactly supported direction in
every exterior near-horizon annulus. The mass and diagonal charge,
absence of the F² mass shift, and coordinate normalization were
derived independently from the specified five-dimensional IIB
truncation and equal-Cartan background, not adjusted to violate
BF. The raw density is twice the canonically normalized quadratic action
(with the common positive Newton prefactor omitted). This is a
fixed-potential static Hessian theorem, not
a QNM or full nonlinear instability theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Moduli.Charge
theorem actual20prime_BF {L H a:ℝ} (lp:0<L) (hp:0<H) (ext:a^2*L^2=6*H^6):
    betaIR L H a diagonalCharge (massSquared L)= -11/36:=by
  rw [physical_BF_factor lp hp ext,diagonal_charge_sq]
  unfold massSquared
  field_simp [lp.ne'] <;>ring
theorem actual20prime_trial_limit {L H a:ℝ} (lp:0<L) (hp:0<H) (ext:a^2*L^2=6*H^6):
    Tendsto (fun ε=>exteriorTrialEnergy L H a diagonalCharge (massSquared L) ε 7) (𝓝[>] (0:ℝ))
      (𝓝 (-107*H^3/(13230*L^5))):=by
  have J:=actual_near_limit lp hp (by norm_num : (0:ℝ)<7) ext diagonalCharge (massSquared L)
  rw [actual20prime_BF lp hp ext,(throat_coefficients (a:=a) lp hp).1] at J
  have E:H^3/L^3*(12/L^2)*((2/105)/7+(-11/36)*7/630)= -107*H^3/(13230*L^5):=by
    field_simp [lp.ne'] <;>ring
  rw [E] at J
  exact J
#print axioms actual20prime_trial_limit
theorem actual20prime_negative_direction {L H a δ:ℝ} (lp:0<L) (hp:0<H) (δp:0<δ)
    (ext:a^2*L^2=6*H^6):
    ∃f:ℝ→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f⊆Ioo H (H+δ) ∧
      (∃u,0<f u) ∧
      (∫u:ℝ in Ioi H,rawDensity L u (exteriorF L H a u) diagonalCharge (Aphys L H a u)
        (massSquared L) (f u) (deriv f u))<0:=by
  have viol:betaIR L H a diagonalCharge (massSquared L)*(7:ℝ)^2< -12:=by
    rw [actual20prime_BF lp hp ext]
    norm_num
  obtain ⟨f,C,S,support,F,neg⟩:=true_negative_C1_compact lp hp (by norm_num : (0:ℝ)<7) δp ext
    diagonalCharge (massSquared L) viol
  refine ⟨f,C,S,support,F,?_⟩
  have E:∀u∈Ioi H,rawDensity L u (exteriorF L H a u) diagonalCharge (Aphys L H a u)
      (massSquared L) (f u) (deriv f u)=
    radialDensity L H a diagonalCharge (massSquared L) u (f u) (deriv f u):=by
    intro u hu;exact true_original_density lp hp hu ext diagonalCharge (massSquared L) (f u) (deriv f u)
  rw [setIntegral_congr_fun measurableSet_Ioi E]
  exact neg
theorem actual_equalSTU_negative {L h δ:ℝ} (lp:0<L) (hp:0<h) (δp:0<δ):
    let q:=2*h^2
    let M:=27*h^4
    let H:=rnRadius q h
    let a:=rnA L M q
    ∃f:ℝ→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f⊆Ioo H (H+δ) ∧
      (∃u,0<f u) ∧
      (∫u:ℝ in Ioi H,rawDensity L u (exteriorF L H a u) diagonalCharge (Aphys L H a u)
        (massSquared L) (f u) (deriv f u))<0:=by
  intro q M H a
  have H0:0<H:=radius_pos (by unfold q;positivity) hp
  have ext:a^2*L^2=6*H^6:=(chosen_extremal lp hp).1
  exact actual20prime_negative_direction lp H0 δp ext
#print axioms actual20prime_BF
#print axioms actual20prime_negative_direction
#print axioms actual_equalSTU_negative
end AdS5CFT4.Gauge.RNScalar

