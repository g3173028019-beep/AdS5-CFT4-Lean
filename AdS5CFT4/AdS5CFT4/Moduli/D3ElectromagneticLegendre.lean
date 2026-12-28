import AdS5CFT4.Moduli.D3ElectromagneticFrame
/-! True nonlinear electric displacement with the axion shift,
and exact inverse of the whole positive determinant branch at
arbitrary relative electric/magnetic orientation. No small-field
or collinearity restriction. Canonical dimensionless D is per μ3
when differentiating with respect to the dimensionless E. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real

def canonicalD(y χ:ℝ)(e b:Vec):Vec:=fun i=>sqrt y*displacement (scale (sqrt y) e) (scale (sqrt y) b) i+χ*b i

def chargeShift(χ:ℝ)(d b:Vec):Vec:=fun i=>d i-χ*b i
def reducedD(y χ:ℝ)(d b:Vec):Vec:=scale (sqrt y)⁻¹ (chargeShift χ d b)
def physicalEFrom(y χ:ℝ)(d b:Vec):Vec:=scale (sqrt y)⁻¹ (electricFrom (reducedD y χ d b) (scale (sqrt y) b))
def einsteinHam(y χ:ℝ)(d b:Vec):ℝ:=ham (reducedD y χ d b) (scale (sqrt y) b)

theorem path_scale(k t:ℝ)(e v:Vec):scale k (path e v t)=path (scale k e) (scale k v) t:=by
  funext i;unfold scale path;ring

theorem dot_path(e b v:Vec)(t:ℝ):dot (path e v t) b=dot e b+t*dot v b:=by unfold path dot;ring

theorem physical_axion_derivative {y χ:ℝ}{e b:Vec}(h:0<einsteinRad y e b)(v:Vec):
    HasDerivAt (fun t=>einsteinLag y χ (path e v t) b) (dot (canonicalD y χ e b) v) 0:=by
  have J:=physical_electric_derivative (e:=scale (sqrt y) e) (b:=scale (sqrt y) b) h (scale (sqrt y) v)
  have W:HasDerivAt (fun t:ℝ=>χ*(dot e b+t*dot v b)) (χ*dot v b) 0:=by
    apply (((hasDerivAt_id (0:ℝ)).mul_const (dot v b)).const_add (dot e b) |>.const_mul χ).congr_deriv
    ring
  have H:(fun t=>einsteinLag y χ (path e v t) b)=
      fun t=>lagrangian (path (scale (sqrt y) e) (scale (sqrt y) v) t) (scale (sqrt y) b)+χ*(dot e b+t*dot v b):=by
    funext t;rw [einsteinLag,path_scale,dot_path]
  rw [H]
  apply (J.add W).congr_deriv
  unfold dot canonicalD scale
  ring

def measuredE(α:ℝ)(e:Vec):Vec:=scale (AdS5CFT4.Moduli.stringScale α) e

theorem actual_physical_electric_momentum {y α χ:ℝ}(yp:0<y)(ap:0<α)(e b v:Vec)
    (h:0<einsteinRad y (measuredE α e) (measuredE α b)):
    HasDerivAt (fun t=>rawD3 α y χ (measuredE α (path e v t)) (measuredE α b))
      (μ3 α*AdS5CFT4.Moduli.stringScale α*dot (canonicalD y χ (measuredE α e) (measuredE α b)) v) 0:=by
  have H:(fun t=>rawD3 α y χ (measuredE α (path e v t)) (measuredE α b))=
    fun t=>μ3 α*einsteinLag y χ (path (measuredE α e) (measuredE α v) t) (measuredE α b):=by
    funext t;rw [actual_frame_lagrangian yp ap];unfold measuredE;rw [path_scale]
  rw [H]
  apply ((physical_axion_derivative h (measuredE α v)).const_mul (μ3 α)).congr_deriv
  unfold measuredE scale dot
  ring

theorem scale_inverse_cancel {y:ℝ}(yp:0<y)(v:Vec):scale (sqrt y) (scale (sqrt y)⁻¹ v)=v:=by
  funext i;unfold scale;field_simp [(sqrt_pos.mpr yp).ne']
theorem scale_inverse_cancel' {y:ℝ}(yp:0<y)(v:Vec):scale (sqrt y)⁻¹ (scale (sqrt y) v)=v:=by
  funext i;unfold scale;field_simp [(sqrt_pos.mpr yp).ne']

theorem reducedD_canonical {y:ℝ}(yp:0<y)(χ:ℝ)(e b:Vec):
    reducedD y χ (canonicalD y χ e b) b=displacement (scale (sqrt y) e) (scale (sqrt y) b):=by
  funext i
  change (√y)⁻¹*(√y*displacement (scale (sqrt y) e) (scale (sqrt y) b) i+χ*b i-χ*b i)=_
  field_simp [(sqrt_pos.mpr yp).ne'] <;>ring

theorem canonical_inverse_real {y:ℝ}(yp:0<y)(χ:ℝ)(d b:Vec):0<einsteinRad y (physicalEFrom y χ d b) b:=by
  unfold einsteinRad physicalEFrom
  rw [scale_inverse_cancel yp]
  exact electricFrom_real _ _

theorem canonical_right_inverse {y:ℝ}(yp:0<y)(χ:ℝ)(d b:Vec):canonicalD y χ (physicalEFrom y χ d b) b=d:=by
  unfold canonicalD physicalEFrom
  rw [scale_inverse_cancel yp,right_inverse]
  funext i;unfold reducedD scale chargeShift
  field_simp [(sqrt_pos.mpr yp).ne'] <;>ring

theorem canonical_left_inverse {y:ℝ}(yp:0<y)(χ:ℝ){e b:Vec}(h:0<einsteinRad y e b):
    physicalEFrom y χ (canonicalD y χ e b) b=e:=by
  rw [physicalEFrom,reducedD_canonical yp,left_inverse h,scale_inverse_cancel' yp]

theorem actual_einstein_E_bijection {y:ℝ}(yp:0<y)(χ:ℝ)(b:Vec):
    ∀d:Vec,∃!e:Vec,0<einsteinRad y e b∧canonicalD y χ e b=d:=by
  intro d
  refine ⟨physicalEFrom y χ d b,⟨canonical_inverse_real yp χ d b,canonical_right_inverse yp χ d b⟩,?_⟩
  intro e h
  rw [←h.2,canonical_left_inverse yp χ h.1]

theorem actual_Einstein_Legendre {y:ℝ}(yp:0<y)(χ:ℝ){e b:Vec}(h:0<einsteinRad y e b):
    dot (canonicalD y χ e b) e-einsteinLag y χ e b=einsteinHam y χ (canonicalD y χ e b) b:=by
  unfold einsteinLag einsteinHam
  rw [reducedD_canonical yp]
  calc
    _=dot (displacement (scale (sqrt y) e) (scale (sqrt y) b)) (scale (sqrt y) e)-
       lagrangian (scale (sqrt y) e) (scale (sqrt y) b):=by unfold canonicalD dot scale;ring
    _=_:=actual_legendre_energy h

/-- Actual physical Legendre energy (μ3 per Einstein-frame volume).
This is not a quantity stipulated to be modular invariant. -/
theorem rawD3_exact_legendre {y α:ℝ}(yp:0<y)(ap:0<α)(χ:ℝ)(d b:Vec):
    μ3 α*dot d (physicalEFrom y χ d b)-rawD3 α y χ (physicalEFrom y χ d b) b=
      μ3 α*einsteinHam y χ d b:=by
  have q:=actual_Einstein_Legendre yp χ (canonical_inverse_real yp χ d b)
  rw [canonical_right_inverse yp χ d b] at q
  rw [actual_frame_lagrangian yp ap,←mul_sub,q]
#print axioms actual_physical_electric_momentum
#print axioms actual_einstein_E_bijection
#print axioms rawD3_exact_legendre
end AdS5CFT4.Moduli.D3BornInfeld
