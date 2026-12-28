import AdS5CFT4.Moduli.GlobalRNGeometry
import AdS5CFT4.Moduli.D3PhaseBoundary
/-! For the true spherical RN family, use the original regular ingoing
Killing generator, measured S³ Gram area and canonical flux. All
parameters refer to the selected equal-Cartan 5d electric sector. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Black Black.Ix Filter Set MeasureTheory Real
open scoped Topology

def horizonBracket(L H a:ℝ):ℝ:=1+2*H^2/L^2-qSq a/H^4
def temperature(L H a:ℝ):ℝ:=horizonBracket L H a/(2*Real.pi*H)

theorem actual_lapse_factor {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(a:ℝ):
    lapse L (mass L H a) a r=(1-H^2/r^2)*(1+(r^2+H^2)/L^2-qSq a/(H^2*r^2)):=by
  unfold lapse mass Charge.blackF qSq
  field_simp [Lp.ne',Hp.ne',rp.ne'];ring

theorem exterior_positive {L H r a:ℝ}(Lp:0<L)(Hp:0<H)(rp:H<r)(h:0≤horizonBracket L H a):
    0<lapse L (mass L H a) a r:=by
  have R:=Hp.trans rp
  have Hr:H^2<r^2:=by nlinarith
  rw [actual_lapse_factor Lp Hp R]
  have H2:0<H^2:=by positivity
  have r2:0<r^2:=by positivity
  have l2:0<L^2:=by positivity
  have A:1-H^2/r^2>0:=sub_pos.mpr ((div_lt_iff₀ r2).mpr (by simpa using Hr))
  have q:0≤qSq a:=by unfold qSq;positivity
  have Q:qSq a/(H^2*r^2)≤qSq a/H^4:=by
    apply div_le_div_of_nonneg_left q (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left Hr.le H2.le]
  have S:2*H^2/L^2<(r^2+H^2)/L^2:=div_lt_div_of_pos_right (by linarith) l2
  unfold horizonBracket at h
  exact mul_pos A (by linarith)

theorem horizon_temperature {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ)(i:Ix):
    Global.roundConnection (lapse L (mass L H a) a) H i v v=
      if i=v then 2*Real.pi*temperature L H a else 0:=by
  have h:=charged_horizon Lp Hp a
  rw [Global.round_components Hp (actual_lapse_jet L (mass L H a) a Hp),h.1,h.2.2]
  cases i <;>simp [Black.symbols,Global.angular,temperature,horizonBracket]
  all_goals field_simp [Hp.ne',pi_ne_zero] <;>ring

theorem positive_temperature_iff {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    0<temperature L H a ↔ qSq a<H^4*(1+2*H^2/L^2):=by
  unfold temperature horizonBracket
  rw [div_pos_iff_of_pos_right (by positivity),sub_pos]
  rw [div_lt_iff₀ (pow_pos Hp 4),mul_comm (1+2*H^2/L^2)]

/-- Source convention A_R=A/L means the total dimensionless R charge
is L times the actual canonical integrated electric flux. -/
def chargeCanonical(G a:ℝ):ℝ:=Real.pi*a/(4*G)
def chargeR(L G a:ℝ):ℝ:=L*chargeCanonical G a
def chemCanonical(H a:ℝ):ℝ:=a/H^2
def chemR(L H a:ℝ):ℝ:=chemCanonical H a/L
def totalFlux(L m H a G r:ℝ):ℝ:=
    ∫ _:Global.S3,Charge.current 1 G (lapse L m a) (Charge.phi H a) r ∂Global.area3

theorem actual_total_charge {r:ℝ}(rp:0<r)(L m H a:ℝ){G:ℝ}(Gp:0<G):
    totalFlux L m H a G r=chargeCanonical G a:=by
  rw [totalFlux,(Charge.Maxwell_and_flux (L:=1) (by norm_num) rp H a G _).2]
  simp [Global.unit3_area,chargeCanonical,smul_eq_mul]
  field_simp [Gp.ne',Real.pi_ne_zero] <;>ring

theorem actual_chem_source {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    Tendsto (fun r=>(Charge.phi H a r-Charge.phi H a H)/L) atTop (𝓝 (chemR L H a)):=by
  have hs := (tendsto_const_nhds (x:=a)).div_atTop
    (tendsto_pow_atTop (show 2≠0 by decide) : Tendsto (fun t : ℝ=>t^2) atTop atTop)
  convert ((tendsto_const_nhds (x:=a/H^2)).sub hs).div_const L using 2
  · simp [Charge.phi]
  · unfold chemR chemCanonical;ring

theorem actual_angular_Gram(L H a:ℝ)(i j:Fin 3):
    Black.metric 1 H (lapse L (mass L H a) a H) (x i) (x j)=Global.angularHorizon H i j:=by
  simp [Black.metric,Global.angularHorizon,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite]

theorem actual_entropy {H:ℝ}(Hp:0<H)(G:ℝ):
    Global.areaEntropy G H=Real.pi^2*H^3/(2*G):=Global.horizon_entropy Hp G

#print axioms exterior_positive
#print axioms horizon_temperature
#print axioms actual_total_charge
#print axioms actual_entropy
end AdS5CFT4.Moduli.Global.RN
