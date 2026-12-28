import AdS5CFT4.Gauge.RNThroatScaling
import AdS5CFT4.Gauge.RNScalarExterior
import AdS5CFT4.Gauge.RNScalarEqualSTU
/-! Finite-temperature charged AdS₂ inner chart from the ORIGINAL
RN5 EF metric and gauge, with fixed charge and actual near-extremal
horizon H+εb. Reuse the independently verified RN lapse scaling,
now retain the original horizon-subtracted vector source potential.
The limiting gauge is A_v=E(y−b), not the extremal gauge Ey with a
missing constant (which would be a frequency shift). -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open AdS5CFT4.Moduli Charge Black Filter Set Real
open AdS5CFT4.Gauge.RNVector.IR (coord radius2 chart_limit)
open scoped Topology BigOperators
def electric(L H a:ℝ):ℝ:=2*a/(L*H^3)
def fIR(L b y:ℝ):ℝ:=(y^2-b^2)/radius2 L
def gaugeIR(L H a b y:ℝ):ℝ:=electric L H a*(y-b)
def cIR(L H a q:ℝ):ℝ:=q*electric L H a*radius2 L

theorem actual_finiteT_gauge {L H a:ℝ}(hl:0<L)(hH:0<H)(b y:ℝ):
    Tendsto (fun ε=>RNScalar.Aphys L (coord H ε b) a (coord H ε y)/ε)
      (𝓝[>] 0) (𝓝 (gaugeIR L H a b y)):=by
  let p:=fun ε=>coord H ε b
  let r:=fun ε=>coord H ε y
  have P:=chart_limit H b
  have R:=chart_limit H y
  have S:Tendsto (fun ε=>a*(r ε+p ε)/(L*(p ε)^2*(r ε)^2))
      (𝓝[>] 0) (𝓝 (a*(H+H)/(L*H^2*H^2))):=
    ((R.add P).const_mul a).div (((P.pow 2).const_mul L).mul (R.pow 2))
      (by positivity)
  have E:(y-b)*(a*(H+H)/(L*H^2*H^2))=gaugeIR L H a b y:=by
    unfold gaugeIR electric;field_simp [hl.ne',hH.ne'] <;>ring
  have J:=S.const_mul (y-b)
  rw [E] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin,P.eventually (Ioi_mem_nhds hH),R.eventually (Ioi_mem_nhds hH)] with ε he hp hy
  change 0<ε at he
  have A:=RNScalar.true_factor_A hl hp hy (a:=a)
  rw [A]
  unfold RNScalar.throatC p r coord
  field_simp [he.ne',hl.ne',show H + ε*b≠0 from hp.ne',show H+ε*y≠0 from hy.ne']
  ring

/-- True finite-temperature tangent-pair limit at fixed b. Unlike
the original zero-temperature throat, it has f(y)=(y²−b²)/R. -/
def throat(L H b y:ℝ)(V W:Black.Ix→ℝ):ℝ:=
  -fIR L b y*V .v*W .v+V .v*W .r+V .r*W .v+
    (H/L)^2*(∑i:Fin 3,V (.x i)*W (.x i))

theorem actual_finiteT_metric {L H a:ℝ}(hl:0<L)(hH:0<H)(ha:a^2*L^2=6*H^6)
    (b y:ℝ)(V W:Black.Ix→ℝ):
    Tendsto (fun ε=>fullPair L (coord H ε y) (RNVector.IR.F L H a b ε y)
      (tangentZoom ε V) (tangentZoom ε W)) (𝓝[>] 0) (𝓝 (throat L H b y V W)):=by
  have C:=(RNVector.IR.coeff_limit hl hH ha b y).1
  have R:=chart_limit H y
  let T:=∑i:Fin 3,V (.x i)*W (.x i)
  have Z:=(((C.neg.const_mul (V .v*W .v)).const_add (V .v*W .r)).const_add (V .r*W .v)).add
    (((R.div_const L).pow 2).const_mul T)
  have eq:V .r*W .v+(V .v*W .r+V .v*W .v*(-((y^2-b^2)/radius2 L)))+T*(H/L)^2=
      throat L H b y V W:=by
    unfold throat fIR T;ring
  rw [←eq]
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (he:0<ε)
  rw [full_pair_components]
  simp only [tangentZoom,T,Pi.add_apply,Pi.mul_apply,Pi.div_apply,Pi.neg_apply]
  field_simp [he.ne']
  ring

theorem actual_charge_parameter {L H a:ℝ}(hl:0<L)(hH:0<H)(ha:a^2*L^2=6*H^6):
    cIR L H a RNScalar.diagonalCharge ^2=2/9:=by
  have E:=universal_IR_field hl hH ha
  have D:cIR L H a RNScalar.diagonalCharge=RNScalar.diagonalCharge*eIR L H a:=by
    unfold cIR electric eIR ellSq radius2;ring
  rw [D,mul_pow,E]
  unfold RNScalar.diagonalCharge
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  norm_num
#print axioms actual_finiteT_gauge
#print axioms actual_finiteT_metric
#print axioms actual_charge_parameter
end AdS5CFT4.Gauge.RNChargedThermalIR
