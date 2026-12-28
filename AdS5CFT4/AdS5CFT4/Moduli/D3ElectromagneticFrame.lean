import AdS5CFT4.Moduli.D3BornInfeldDuality
import AdS5CFT4.Moduli.D3BIonFluxDictionary
/-! General constant-axion, constant-dilaton D3 electromagnetic
action in an Einstein-orthonormal tangent frame. All three electric
and magnetic components are independent. The dimensionless F here
is 2πα′ times the physical field strength. The D3 charge μ3 and
the Einstein/string metric relation are the usual classical IIB
DBI+WZ inputs, not deduced from SYM. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real Matrix
open scoped Matrix

def eta4:Matrix (Fin 4) (Fin 4) ℝ:=!![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
def F4(e b:Vec):Matrix (Fin 4) (Fin 4) ℝ:=
    !![0,e 0,e 1,e 2;-e 0,0,b 2,-b 1;-e 1,-b 2,0,b 0;-e 2,b 1,-b 0,0]
theorem actual_electromagnetic_matrix(e b:Vec):matrix e b=eta4+F4 e b:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [matrix,eta4,F4]
theorem actual_Lorentz_two_form(e b:Vec)(i j:Fin 4):F4 e b i j= -F4 e b j i:=by
  fin_cases i <;>fin_cases j <;>norm_num [F4]
theorem actual_half_wedge(e b:Vec):D3BIon.halfWedge (F4 e b)=dot e b:=by
  norm_num [D3BIon.halfWedge,F4,dot]

def einsteinRad(y:ℝ)(e b:Vec):ℝ:=radicand (scale (sqrt y) e) (scale (sqrt y) b)
def stringPullback(y:ℝ)(e b:Vec):Matrix (Fin 4) (Fin 4) ℝ:=(sqrt y)⁻¹ • eta4+F4 e b

theorem actual_string_frame_pullback {y:ℝ}(yp:0<y)(e b:Vec):
    stringPullback y e b=(sqrt y)⁻¹ • matrix (scale (sqrt y) e) (scale (sqrt y) b):=by
  have s:√y≠0:=(sqrt_pos.mpr yp).ne'
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [stringPullback,matrix,eta4,F4,scale,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [s]

theorem actual_string_determinant {y:ℝ}(yp:0<y)(e b:Vec):
    -(stringPullback y e b).det=einsteinRad y e b/y^2:=by
  rw [actual_string_frame_pullback yp,Matrix.det_smul,Fintype.card_fin,←mul_neg,actual_DBI_det]
  change (√y)⁻¹ ^4*einsteinRad y e b=_
  have h4:(√y)^4=y^2:=by calc _=((√y)^2)^2:=by ring
    _=_:=by rw [sq_sqrt yp.le]
  rw [inv_pow,h4,div_eq_mul_inv];ring

theorem explicit_einstein_rad {y:ℝ}(yp:0<y)(e b:Vec):einsteinRad y e b=1+y*sq b-y*sq e-y^2*(dot e b)^2:=by
  unfold einsteinRad radicand D scale sq dot
  have s2:(√y)^2=y:=sq_sqrt yp.le
  ring_nf
  have h4:(√y)^4=y^2:=by calc _=((√y)^2)^2:=by ring
    _=_:=by rw [s2]
  simp only [s2,h4]
  ring

def μ3(α:ℝ):ℝ:=1/((2*π)^3*α^2)
theorem actual_D3_charge {y α:ℝ}(yp:0<y)(ap:0<α):D3BIon.mu3 (1/y) α=μ3 α:=by
  unfold D3BIon.mu3 Probe4.tension3 μ3
  field_simp [yp.ne',ap.ne',pi_pos.ne']

def rawD3(α y χ:ℝ)(e b:Vec):ℝ:=
    D3BIon.mu3 (1/y) α*(1-y*sqrt (-(stringPullback y e b).det)+χ*D3BIon.halfWedge (F4 e b))
def einsteinLag(y χ:ℝ)(e b:Vec):ℝ:=lagrangian (scale (sqrt y) e) (scale (sqrt y) b)+χ*dot e b
/-- Original string-frame DBI and induced axion WZ, with constant
static reference subtraction, give exact Einstein-frame density. -/
theorem actual_frame_lagrangian {y α:ℝ}(yp:0<y)(ap:0<α)(χ:ℝ)(e b:Vec):
    rawD3 α y χ e b=μ3 α*einsteinLag y χ e b:=by
  rw [rawD3,actual_D3_charge yp ap,actual_string_determinant yp,actual_half_wedge,Real.sqrt_div' _ (sq_nonneg y),sqrt_sq yp.le]
  unfold einsteinLag lagrangian einsteinRad
  field_simp [yp.ne']
#print axioms actual_half_wedge
#print axioms actual_string_determinant
#print axioms actual_frame_lagrangian
end AdS5CFT4.Moduli.D3BornInfeld
