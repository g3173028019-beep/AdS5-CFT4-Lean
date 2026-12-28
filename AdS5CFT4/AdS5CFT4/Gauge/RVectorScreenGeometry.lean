import AdS5CFT4.Gauge.AxionScreenGeometry
/-! Neutral D3, static transverse Abelian R-current screening.
Polarization A_{x⁰}, wave direction x²; unlike the minimal scalar, two
inverse metrics are used to raise actual F. The compact radial measure
is u⁻¹, not u⁻³. m=M/(π T) is the dimensionless spatial screening mass.
-/
noncomputable section
namespace AdS5CFT4.Gauge.RVectorScreen
open AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear Real
open AdS5CFT4.Moduli.Black.Ix

def p(u:ℝ):ℝ:=(1-u^4)/u
def w(u:ℝ):ℝ:=1/u

def pol (i:Ix):ℝ:=if i=x 0 then 1 else 0
def grad (a b:ℝ):Ix→ℝ:=AxionScreen.staticGrad a b
def field (a b:ℝ) (i j:Ix):ℝ:=grad a b i*pol j-pol i*grad a b j
def raise (L H r a b:ℝ) (i j:Ix):ℝ:=
  sum5 (fun k=>sum5 (fun l=>inverse L r (lapse L H r) i k*
    inverse L r (lapse L H r) j l*field a b k l))
def density (L H r a b:ℝ) (i j:Ix):ℝ:=
  sqrt (-((metricBlock (AxionScreen.bareJet L H r)).det))*raise L H r a b i j
/-- True F=r,x² derivatives wedged against the x⁰ polarization.
All indexed metric components are evaluated before reducing weights. -/
theorem actual_maxwell_rows {L H r:ℝ}(hl:0<L)(hr:0<r)(a b:ℝ):
    density L H r a b .r (.x 0)=r/L*lapse L H r*a ∧
    density L H r a b (.x 2) (.x 0)=L/r*b ∧
    density L H r a b .v (.x 0)=r/L*a:=by
  simp only [density]
  rw [volume_det (AxionScreen.bareJet L H r) hl hr]
  norm_num [raise,sum5,inverse,field,grad,pol,AxionScreen.staticGrad,Fin.sum_univ_three,area,AxionScreen.bareJet]
  refine ⟨?_,?_,?_⟩ <;>
    field_simp [hl.ne',hr.ne'] <;>ring
/-- Actual Maxwell quadratic density (1/2 F_{ij}F^{ij}), with coupling
and common positive overall normalization suppressed. -/
def originalEnergy (L H r a b:ℝ):ℝ:=
  (1/2)*sum5 (fun i=>sum5 (fun j=>field a b i j*density L H r a b i j))

theorem actual_energy {L H r:ℝ}(hl:0<L)(hr:0<r)(a b:ℝ):
    originalEnergy L H r a b=r/L*lapse L H r*a^2+L/r*b^2:=by
  simp only [originalEnergy,density]
  simp_rw [volume_det (AxionScreen.bareJet L H r) hl hr]
  norm_num [raise,sum5,inverse,field,grad,pol,AxionScreen.staticGrad,Fin.sum_univ_three,area,AxionScreen.bareJet]
  field_simp [hl.ne',hr.ne'] <;>ring
theorem compact_energy {L H u:ℝ}(hl:0<L)(hh:0<H)(hu:0<u)(a b:ℝ):
    (H/u^2)*originalEnergy L H (H/u) (-(u^2/H)*a) (H/L^2*b)=
      H^2/L^3*(p u*a^2+w u*b^2):=by
  rw [actual_energy hl (div_pos hh hu)]
  unfold p w lapse
  field_simp [hl.ne',hh.ne',hu.ne'] <;>ring

theorem compact_radial {L H u:ℝ}(hl:0<L)(hh:0<H)(hu:0<u)(a:ℝ):
    (H/u)/L*lapse L H (H/u)*(-(u^2/H)*a)= -(H^2/L^3)*(p u*a):=by
  unfold p lapse
  field_simp [hl.ne',hh.ne',hu.ne'] <;>ring

theorem compact_spatial {L H u:ℝ}(hl:0<L)(hh:0<H)(hu:0<u):
    L/(H/u)*(H/L^2)^2=H/L^3*u^2*w u:=by
  unfold w
  field_simp [hl.ne',hh.ne',hu.ne'] <;>ring
#print axioms actual_maxwell_rows
#print axioms actual_energy
#print axioms compact_energy
end AdS5CFT4.Gauge.RVectorScreen
