import AdS5CFT4.Moduli.D5GaugeElectricDet
import AdS5CFT4.Moduli.D5ThermalLatitudeHessian
/-! Exact electric elimination in the *perturbed* D5 determinant.
The additional WZ potential is the same supplied RR primitive;
this selected internal/mixed gauge two-form wedges to zero with
the internal four-form, so contributes no independent WZ term.
The determinant has the measured structure R^8[(1−e²)S+C]
with S,C independent of the electric field. Hence a fresh
Legendre transform, rather than fixing e at its unperturbed value,
computes the gauge-mode physical fixed-charge action. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Real Set Filter Localization.D5Flux
open scoped Topology

def gaugeLag(θ S C e:ℝ):ℝ:=
    -(sin θ)^4*sqrt (S+C-S*e^2)+potential θ*e

def fixedQ(θ q:ℝ):ℝ:=q-potential θ
def Wnorm(θ q S:ℝ):ℝ:=sqrt ((sin θ)^8+(fixedQ θ q)^2/S)
def optElectric(θ q S C:ℝ):ℝ:=fixedQ θ q*sqrt (S+C)/(S*Wnorm θ q S)
def fixedEnergy(θ q S C:ℝ):ℝ:=sqrt (S+C)*Wnorm θ q S

theorem actual_DBI_gaugeLag{L f e θ:ℝ}(Lp:0<L)(hf:f≠0)(T:θ∈Ioo (0:ℝ) π)
    (he:1-e^2≠0)(t amp:ℝ)(p:V2)(a b k:V4)
    (h:0≤(1-e^2)*S (L*sin θ) amp t a b+crossFactor f (L*sin θ) amp t p a b k):
    -sqrt (-(dbiSix f e (L*sin θ) t amp p a b k).det)/L^4+potential θ*e=
      gaugeLag θ (S (L*sin θ) amp t a b) (crossFactor f (L*sin θ) amp t p a b k) e:=by
  have R:0<L*sin θ:=mul_pos Lp (sin_pos_of_pos_of_lt_pi T.1 T.2)
  rw [actual_D5_gauge_det hf he R.ne']
  have U:(L*sin θ)^8=((L*sin θ)^4)^2:=by ring
  rw [U,sqrt_mul (by positivity),sqrt_sq (pow_nonneg R.le _)]
  unfold gaugeLag
  have E:(1-e^2)*S (L*sin θ) amp t a b+crossFactor f (L*sin θ) amp t p a b k=
      S (L*sin θ) amp t a b+crossFactor f (L*sin θ) amp t p a b k-S (L*sin θ) amp t a b*e^2:=by ring
  rw [E]
  field_simp [Lp.ne']

theorem actual_electric_derivative(θ S C:ℝ){e:ℝ}(h:0<S+C-S*e^2):
    HasDerivAt (gaugeLag θ S C) ((sin θ)^4*S*e/sqrt (S+C-S*e^2)+potential θ) e:=by
  have A:=(((hasDerivAt_id' e).pow 2).const_mul S)
  have B:=((hasDerivAt_const e (S+C)).sub A).sqrt h.ne'
  have H:=(B.const_mul (-(sin θ)^4)).add ((hasDerivAt_id' e).const_mul (potential θ))
  apply H.congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

theorem optimal_actual_root{θ q S C:ℝ}(T:θ∈Ioo (0:ℝ) π)(hs:0<S)(ha:0<S+C):
    S+C-S*(optElectric θ q S C)^2=
      (S+C)*((sin θ)^4)^2/(Wnorm θ q S)^2:=by
  have p:=sin_pos_of_pos_of_lt_pi T.1 T.2
  have W:0<(sin θ)^8+(fixedQ θ q)^2/S:=by positivity
  have WP:0<Wnorm θ q S:=sqrt_pos.mpr W
  have E:(Wnorm θ q S)^2=(sin θ)^8+(fixedQ θ q)^2/S:=sq_sqrt W.le
  unfold optElectric
  calc
    _=(S+C)*((Wnorm θ q S)^2-(fixedQ θ q)^2/S)/(Wnorm θ q S)^2:=by
      field_simp [hs.ne',WP.ne']
      rw [sq_sqrt ha.le]
      ring
    _=_:=by rw [E];ring

theorem actual_optimal_sqrt{θ q S C:ℝ}(T:θ∈Ioo (0:ℝ) π)(hs:0<S)(ha:0<S+C):
    sqrt (S+C-S*(optElectric θ q S C)^2)=sqrt (S+C)*(sin θ)^4/Wnorm θ q S:=by
  have p:=sin_pos_of_pos_of_lt_pi T.1 T.2
  have W:0<(sin θ)^8+(fixedQ θ q)^2/S:=by positivity
  have WP:0<Wnorm θ q S:=sqrt_pos.mpr W
  rw [optimal_actual_root T hs ha,sqrt_div (by positivity),sqrt_mul ha.le,
    sqrt_sq (by positivity:(0:ℝ)≤(sin θ)^4),sqrt_sq WP.le]

theorem actual_fixed_charge_gauge{θ q S C:ℝ}(T:θ∈Ioo (0:ℝ) π)(hs:0<S)(ha:0<S+C):
    HasDerivAt (gaugeLag θ S C) q (optElectric θ q S C) ∧
      q*optElectric θ q S C-gaugeLag θ S C (optElectric θ q S C)=fixedEnergy θ q S C:=by
  have p:=sin_pos_of_pos_of_lt_pi T.1 T.2
  have W:0<(sin θ)^8+(fixedQ θ q)^2/S:=by positivity
  have WP:0<Wnorm θ q S:=sqrt_pos.mpr W
  have E:(Wnorm θ q S)^2=(sin θ)^8+(fixedQ θ q)^2/S:=sq_sqrt W.le
  have AP:0<sqrt (S+C):=sqrt_pos.mpr ha
  have J:0<S+C-S*(optElectric θ q S C)^2:=by rw [optimal_actual_root T hs ha];positivity
  constructor
  · apply (actual_electric_derivative θ S C J).congr_deriv
    rw [actual_optimal_sqrt T hs ha,optElectric]
    field_simp [p.ne',WP.ne',AP.ne',hs.ne']
    unfold fixedQ
    ring
  · unfold gaugeLag fixedEnergy
    rw [actual_optimal_sqrt T hs ha,optElectric]
    calc
      _=sqrt (S+C)/Wnorm θ q S*((sin θ)^8+(fixedQ θ q)^2/S):=by
        unfold fixedQ
        field_simp [WP.ne',hs.ne']
        ring
      _=_:=by rw [←E];field_simp [WP.ne']

/-- The actual unperturbed fixed-charge branch, used only as the
base point of the perturbation. -/
theorem actual_electric_base{θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    optElectric θ (balance θ) 1 0=cos θ ∧ fixedEnergy θ (balance θ) 1 0=(sin θ)^3:=by
  have W:Wnorm θ (balance θ) 1=tension θ (balance θ):=by
    unfold Wnorm tension energySq fixedQ
    simp
  have Q:fixedQ θ (balance θ)=(sin θ)^3*cos θ:=by unfold fixedQ potential;ring
  unfold optElectric fixedEnergy
  rw [Q,W,saddle_tension (Ioo_subset_Icc_self T)]
  simp
  field_simp [(sin_pos_of_pos_of_lt_pi T.1 T.2).ne']

theorem actual_fixedEnergy_square{θ q S C:ℝ}(hs:0<S)(ha:0≤S+C):
    (fixedEnergy θ q S C)^2=(S+C)*((sin θ)^8+(fixedQ θ q)^2/S):=by
  unfold fixedEnergy Wnorm
  rw [mul_pow,sq_sqrt ha,sq_sqrt (by positivity)]

#print axioms actual_DBI_gaugeLag
#print axioms actual_fixed_charge_gauge
#print axioms actual_electric_base
#print axioms actual_fixedEnergy_square
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
