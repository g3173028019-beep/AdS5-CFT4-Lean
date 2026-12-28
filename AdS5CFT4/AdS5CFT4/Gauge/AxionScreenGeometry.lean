import AdS5CFT4.Gauge.HotShearAction
/-! Static, neutral planar AdS5 black brane axion, with the actual original
EF metric and canonical massless scalar kinetic density (constant dilaton
IIB axion truncation as physical input). Let u=H/r with H the physical
horizon radius; boundary spatial wave number M=m H/L² carries dimensionless
m=M/(πT). The Lorentzian static contraction is identical to the Euclidean
static radial equation; there is no retarded frequency assumption here. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear Real
open AdS5CFT4.Moduli.Black.Ix

def p(u:ℝ):ℝ:=(1-u^4)/u^3
def w(u:ℝ):ℝ:=1/u^3
def bareJet(L H r:ℝ):Jet:=⟨r,L,lapse L H r,lapseD L H r,0,0,0,0,0⟩
def staticGrad(dr dx:ℝ):Ix→ℝ
  | v=>0
  | r=>dr
  | x i=>if i=2 then dx else 0
def originalDensity(L H r dr dx:ℝ):ℝ:=
    sqrt (-((metricBlock (bareJet L H r)).det))*sum5 (fun i=>sum5 (fun j=>
      inverse L r (lapse L H r) i j*staticGrad dr dx i*staticGrad dr dx j))
theorem actual_static_density {L H r:ℝ}(Lp:0<L)(rp:0<r)(dr dx:ℝ):
    originalDensity L H r dr dx=area L r*(lapse L H r*dr^2+(L/r)^2*dx^2):=by
  unfold originalDensity
  rw [volume_det (bareJet L H r) Lp rp]
  unfold bareJet
  norm_num [sum5,inverse,staticGrad,Fin.sum_univ_three]
  field_simp [Lp.ne',rp.ne'] <;>ring <;>simp

theorem exact_compact_action {L H u:ℝ}(Lp:0<L)(Hp:0<H)(up:0<u)(a b:ℝ):
    (H/u^2)*originalDensity L H (H/u) (-(u^2/H)*a) ((H/L^2)*b)=
       H^4/L^5*(p u*a^2+w u*b^2):=by
  rw [actual_static_density Lp (div_pos Hp up)]
  unfold area lapse p w
  field_simp [Lp.ne',Hp.ne',up.ne'] <;>ring

theorem actual_radial_current {L H u:ℝ}(Lp:0<L)(Hp:0<H)(up:0<u)(a:ℝ):
    area L (H/u)*lapse L H (H/u)*(-(u^2/H)*a)= -(H^4/L^5)*(p u*a):=by
  unfold area lapse p;field_simp [Lp.ne',Hp.ne',up.ne'] <;>ring

theorem actual_spatial_weight {L H u:ℝ}(Lp:0<L)(Hp:0<H)(up:0<u):
    area L (H/u)*(L/(H/u))^2*(H/L^2)^2=H^3/L^5*u^2*w u:=by
  unfold area w;field_simp [Lp.ne',Hp.ne',up.ne'] <;>ring

theorem radial_coordinate_jet {H r:ℝ}(rp:0<r):HasDerivAt (fun q=>H/q) (-H/r^2) r:=by
  convert ((hasDerivAt_id' r).inv rp.ne').const_mul H using 1 <;>first | rfl | ring

theorem inverse_radial_jet {H r:ℝ}(Hp:0<H)(rp:0<r):
    HasDerivAt (fun q=>H/q) (-((H/r)^2/H)) r:=by
  convert radial_coordinate_jet (H:=H) rp using 1
  field_simp [Hp.ne',rp.ne'] <;>ring

theorem physical_temperature {L H:ℝ}(Lp:0<L)(Hp:0<H)(m:ℝ):m*H/L^2= m*π*(H/(π*L^2)):=by
  field_simp [Lp.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_static_density
#print axioms exact_compact_action
end AdS5CFT4.Gauge.AxionScreen
