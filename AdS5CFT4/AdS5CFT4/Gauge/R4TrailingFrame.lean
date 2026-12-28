import AdS5CFT4.Moduli.D3BlackEinstein
/-! Specified leading IIB α′³ corrected ten-dimensional metric in
Einstein frame. Coordinates of arXiv:1305.2237v2 (13)-(17) and
1110.0526 (6)-(7), y=(H/r)^4. Dilaton perturbation from GKT
hep-th/9805156v4 (40)-(41). γ=ζ(3)/(8 λ^(3/2)) dimensionless.
Exponentials are convenient smooth representatives of the supplied
first-order jets; higher powers of γ are not asserted to be exact
solutions. Fundamental string uses the string frame, i.e. metric
multiplied by e^{(φ-φ∞)/2}; constant radius/tension convention as
in the leading D3 dictionary. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Trailing
open Real
open AdS5CFT4.Moduli.Black

def a(y:ℝ):ℝ:= -(1625/8)*y-175*y^2+(10005/16)*y^3
def b(y:ℝ):ℝ:= (325/8)*y+(1075/32)*y^2-(4835/32)*y^3
def c(y:ℝ):ℝ:= (15/32)*(1+y)*y^2
def k(y:ℝ):ℝ:=a y+4*b y
def dil(y:ℝ):ℝ:= -(45/8)*(y+y^2/2+y^3/3)
def tempCoeff:ℝ:=k 1-b 1
theorem k_actual(y:ℝ):k y= -(325/8)*y-(325/8)*y^2+(335/16)*y^3:=by unfold k a b;ring
theorem temp_actual:tempCoeff=265/16:=by norm_num [tempCoeff,k,a,b]
def y(H r:ℝ):ℝ:=H^4/r^4
def temporalEin(L H γ r:ℝ):ℝ:=lapse L H r*exp (2*γ*k (y H r))
def spatialEin(L r:ℝ):ℝ:=r^2/L^2
def radialEin(L H γ r:ℝ):ℝ:=exp (2*γ*b (y H r))/lapse L H r
def internalEin(L H γ r:ℝ):ℝ:=L^2*exp (2*γ*c (y H r))
def dilFactor(H γ r:ℝ):ℝ:=exp (γ*dil (y H r)/2)
def temporal(L H γ r:ℝ):ℝ:=dilFactor H γ r*temporalEin L H γ r
def spatial(L H γ r:ℝ):ℝ:=dilFactor H γ r*spatialEin L r
def radial(L H γ r:ℝ):ℝ:=dilFactor H γ r*radialEin L H γ r
def internal(L H γ r:ℝ):ℝ:=dilFactor H γ r*internalEin L H γ r
def horizonRatio(γ Y:ℝ):ℝ:=(1-Y)*exp (2*γ*k Y)

theorem ratio_original {L r:ℝ}(hl:0<L)(hr:0<r)(H γ:ℝ):
    temporal L H γ r/spatial L H γ r=horizonRatio γ (y H r):=by
  unfold temporal spatial temporalEin spatialEin horizonRatio dilFactor
  unfold lapse y
  field_simp [hl.ne',hr.ne',(exp_pos _).ne'] <;>ring
theorem spatial_pos {L r:ℝ}(hl:0<L)(hr:0<r)(H γ:ℝ):0<spatial L H γ r:=by unfold spatial spatialEin dilFactor;positivity

theorem actual_spacetime_horizon {L H:ℝ}(hl:0<L)(hH:0<H)(γ:ℝ):
    temporal L H γ H=0:=by
  unfold temporal temporalEin lapse
  have F:H^2-H^4/H^2=0:=by field_simp [hH.ne'];ring
  rw [F];ring
theorem y_at_horizon {H:ℝ}(hH:0<H):y H H=1:=by unfold y;field_simp [hH.ne']

/-- At fixed γ the corrected horizon derivative of the temporal string
metric. The true temperature readout cancels the common conformal
string factor; the conical normalization is used only for this
specified smooth metric. -/
theorem actual_temporal_jet {L H:ℝ}(hl:0<L)(hH:0<H)(γ:ℝ):
    HasDerivAt (temporal L H γ) (4*H/L^2*exp (2*γ*k 1+γ*dil 1/2)) H:=by
  have Q:HasDerivAt (lapse L H) (lapseD L H H) H:=lapse_derivative L H hH
  have q0:lapse L H H=0:=by unfold lapse;field_simp [hH.ne'];ring
  have q1:lapseD L H H=4*H/L^2:=by unfold lapseD;field_simp [hH.ne'];ring
  have dy:DifferentiableAt ℝ (y H) H:=by
    unfold y
    exact (differentiableAt_const _).div (differentiableAt_id (𝕜:=ℝ) (x:=H) |>.pow 4) (pow_ne_zero 4 hH.ne')
  have Dd:DifferentiableAt ℝ dil (y H H):=by unfold dil;fun_prop
  have Dk:DifferentiableAt ℝ k (y H H):=by unfold k a b;fun_prop
  have Dd1:DifferentiableAt ℝ (fun r=>dil (y H r)) H:=Dd.comp H dy
  have Dk1:DifferentiableAt ℝ (fun r=>k (y H r)) H:=Dk.comp H dy
  have D1:DifferentiableAt ℝ (fun r=>exp (γ*dil (y H r)/2)) H:=((Dd1.const_mul γ).div_const 2).exp
  have D2:DifferentiableAt ℝ (fun r=>exp (2*γ*k (y H r))) H:=(Dk1.const_mul (2*γ)).exp
  have J:=D1.hasDerivAt.fun_mul (Q.fun_mul D2.hasDerivAt)
  convert J using 1
  · funext t;rfl
  · rw [q0,q1,y_at_horizon hH,exp_add];ring
def productG(L H γ r:ℝ):ℝ:=exp (2*γ*(k (y H r)+b (y H r))+γ*dil (y H r))
theorem actual_radial_temporal_product {L H r:ℝ}(hl:0<L)(hH:0<H)(hr:H<r)(γ:ℝ):
    temporal L H γ r*radial L H γ r=productG L H γ r:=by
  have F:0<lapse L H r:=by
    unfold lapse
    have rp:=hH.trans hr
    have P:=pow_lt_pow_left₀ hr hH.le (by decide:4≠0)
    apply div_pos _ (sq_pos_of_pos hl)
    apply sub_pos.mpr
    apply (div_lt_iff₀ (sq_pos_of_pos rp)).mpr
    nlinarith only [P]
  unfold temporal radial temporalEin radialEin dilFactor productG
  rw [show 2*γ*(k (y H r)+b (y H r))+γ*dil (y H r)=
      γ*dil (y H r)/2+2*γ*k (y H r)+γ*dil (y H r)/2+2*γ*b (y H r) by ring]
  simp_rw [exp_add]
  field_simp [F.ne'] <;>ring

def temperature(L H γ:ℝ):ℝ:=
    deriv (temporal L H γ) H/(4*π*sqrt (productG L H γ H))
theorem actual_temperature {L H:ℝ}(hl:0<L)(hH:0<H)(γ:ℝ):
    temperature L H γ=H/(π*L^2)*exp (γ*tempCoeff):=by
  rw [temperature,(actual_temporal_jet hl hH γ).deriv,productG,y_at_horizon hH]
  have E:exp (2*γ*(k 1+b 1)+γ*dil 1)=
    (exp ((2*γ*(k 1+b 1)+γ*dil 1)/2))^2:=by
    rw [pow_two,←exp_add];congr 1;ring
  rw [E,sqrt_sq (exp_pos _).le]
  unfold tempCoeff
  rw [show 2*γ*k 1+γ*dil 1/2 =
      γ*(k 1-b 1)+(2*γ*(k 1+b 1)+γ*dil 1)/2 by ring,exp_add]
  field_simp [(exp_pos _).ne',pi_ne_zero,hl.ne'] <;>ring

def horizonAtT(L T γ:ℝ):ℝ:=π*L^2*T*exp (-γ*tempCoeff)
theorem Hpos {L T:ℝ}(hl:0<L)(hT:0<T)(γ:ℝ):0<horizonAtT L T γ:=by unfold horizonAtT;positivity
theorem true_fixed_T {L T:ℝ}(hl:0<L)(hT:0<T)(γ:ℝ):temperature L (horizonAtT L T γ) γ=T:=by
  rw [actual_temperature hl (Hpos hl hT γ),horizonAtT,show -γ*tempCoeff=-(γ*tempCoeff) by ring,exp_neg]
  field_simp [hl.ne',pi_ne_zero,(exp_pos _).ne'] <;>ring
#print axioms ratio_original
#print axioms actual_temporal_jet
#print axioms actual_radial_temporal_product
#print axioms actual_temperature
#print axioms true_fixed_T
end AdS5CFT4.Gauge.R4Trailing
