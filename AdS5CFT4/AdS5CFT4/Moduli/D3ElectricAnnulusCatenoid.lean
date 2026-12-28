import AdS5CFT4.Moduli.D3ElectricAnnulusVariation
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Actual catenoid profile with two free boundary radii.
The dimensionless electric parameters b_i=E_i/T have |b_i|<1.
The boundary momenta come from the signed endpoint terms, so the
relative rapidity is fixed by the variational problem. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Moduli.ElectricAnnulus
def tilt(a u y:ℝ):ℝ:=u+y/a
def radius(a u y:ℝ):ℝ:=a*cosh (tilt a u y)
def slope(a u y:ℝ):ℝ:=sinh (tilt a u y)
def rapidity(b0 b1:ℝ):ℝ:=artanh b1-artanh b0
def neck(d b0 b1:ℝ):ℝ:=d/rapidity b0 b1
lemma rapidity_pos{b0 b1:ℝ}(b0l:-1<b0)(b1u:b1<1)(h:b0<b1):0<rapidity b0 b1:=
 sub_pos.mpr (Real.artanh_lt_artanh b0l b1u h)
lemma neck_pos{d b0 b1:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1):0<neck d b0 b1:=
 div_pos hd (rapidity_pos b0l b1u h)
lemma tilt_jet(a u y:ℝ):HasDerivAt (tilt a u) (1/a) y:=by
 unfold tilt
 exact ((hasDerivAt_id y).div_const a).const_add u
theorem radius_jet{a:ℝ}(ha:0<a)(u y:ℝ):HasDerivAt (radius a u) (slope a u y) y:=by
 have E:=(Real.hasDerivAt_cosh (tilt a u y)).comp y (tilt_jet a u y)
 apply (E.const_mul a).congr_deriv
 unfold slope
 field_simp
theorem slope_jet(a u y:ℝ):HasDerivAt (slope a u) (cosh (tilt a u y)/a) y:=by
 convert (Real.hasDerivAt_sinh (tilt a u y)).comp y (tilt_jet a u y) using 1
 · rfl
 · ring
lemma slope_sqrt(a u y:ℝ):sqrt (1+(slope a u y)^2)=cosh (tilt a u y):=by
 rw [slope,←Real.cosh_sq',Real.sqrt_sq (Real.cosh_pos _).le]
lemma radius_lower{a:ℝ}(ha:0<a)(u y:ℝ):a≤radius a u y:=by
 unfold radius
 exact le_mul_of_one_le_right ha.le (Real.one_le_cosh _)
lemma actual_momentum(a u y:ℝ):coeffp (radius a u y) (slope a u y)=a*sinh (tilt a u y):=by
 unfold coeffp
 rw [slope_sqrt,radius,slope]
 field_simp [(Real.cosh_pos _).ne']
lemma momentum_jet{a:ℝ}(ha:0<a)(u y:ℝ):
 HasDerivAt (fun s=>coeffp (radius a u s) (slope a u s))
    (coeffρ (slope a u y)) y:=by
 simp only [actual_momentum,coeffρ,slope_sqrt]
 have E:=(slope_jet a u y).const_mul a
 convert E using 1
 · rfl
 · field_simp
lemma endpoint_left{b:ℝ}(hb:b∈Ioo (-1) 1)(a:ℝ):
 coeffp (radius a (artanh b) 0) (slope a (artanh b) 0)=b*radius a (artanh b) 0:=by
 rw [actual_momentum,radius]
 have H:tilt a (artanh b) 0=artanh b:=by simp [tilt]
 rw [H]
 have E:=Real.tanh_artanh hb
 rw [Real.tanh_eq_sinh_div_cosh] at E
 have Z:cosh (artanh b)≠0:=(Real.cosh_pos _).ne'
 rw [(div_eq_iff Z).mp E];ring
lemma right_tilt{d b0 b1:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1):
 tilt (neck d b0 b1) (artanh b0) d=artanh b1:=by
 unfold tilt neck rapidity
 rw [div_div_eq_mul_div]
 field_simp [hd.ne',show artanh b1-artanh b0≠0 from (rapidity_pos b0l b1u h).ne']
 ring
lemma endpoint_right{d b0 b1:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1):
 coeffp (radius (neck d b0 b1) (artanh b0) d) (slope (neck d b0 b1) (artanh b0) d)=
 b1*radius (neck d b0 b1) (artanh b0) d:=by
 rw [actual_momentum,radius,right_tilt hd b0l b1u h]
 have E:=Real.tanh_artanh (show b1∈Ioo (-1) 1 from ⟨b0l.trans h,b1u⟩)
 rw [Real.tanh_eq_sinh_div_cosh] at E
 rw [(div_eq_iff (Real.cosh_pos _).ne').mp E];ring
theorem actual_first_variation_zero{d b0 b1 T:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1)
 (η v:ℝ→ℝ)(hη:Continuous η)(hv:Continuous v)(jet:∀y,HasDerivAt η (v y) y):
 firstVariation T d (T*b0) (T*b1) (radius (neck d b0 b1) (artanh b0))
   (slope (neck d b0 b1) (artanh b0)) η v=0:=by
 let a:=neck d b0 b1
 let u:=artanh b0
 have ha:0<a:=neck_pos hd b0l b1u h
 let f(y:ℝ):ℝ:=coeffp (radius a u y) (slope a u y)*η y
 have J(y:ℝ):HasDerivAt f (densityJet (radius a u y) (slope a u y) (η y) (v y)) y:=by
  apply ((momentum_jet ha u y).fun_mul (jet y)).congr_deriv
  unfold densityJet;ring
 have CF:Continuous f:=continuous_iff_continuousAt.mpr fun y=>(J y).continuousAt
 have DI:Continuous (fun y=>densityJet (radius a u y) (slope a u y) (η y) (v y)):=by
  simp only [densityJet,coeffρ,slope_sqrt,actual_momentum]
  unfold tilt;fun_prop
 have E: (∫y in 0..d,densityJet (radius a u y) (slope a u y) (η y) (v y))=f d-f 0:=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le CF.continuousOn
    (fun y _=>J y) (DI.intervalIntegrable _ _)
 change firstVariation T d (T*b0) (T*b1) (radius a u) (slope a u) η v=0
 unfold firstVariation
 rw [E]
 unfold f
 rw [endpoint_right hd b0l b1u h,endpoint_left ⟨b0l,h.trans b1u⟩]
 ring
theorem actual_stationary_annulus{d b0 b1 T:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1)
 (η v:ℝ→ℝ)(hη:Continuous η)(hv:Continuous v)(jet:∀y,HasDerivAt η (v y) y):
 HasDerivAt (fun e=>action T d (T*b0) (T*b1)
  (fun y=>radius (neck d b0 b1) (artanh b0) y+e*η y)
  (fun y=>slope (neck d b0 b1) (artanh b0) y+e*v y)) 0 0:=by
 have Cρ:Continuous (radius (neck d b0 b1) (artanh b0)):=by unfold radius tilt;fun_prop
 have Cp:Continuous (slope (neck d b0 b1) (artanh b0)):=by unfold slope tilt;fun_prop
 have E:=actual_action_first_variation T d (T*b0) (T*b1) hd.le _ _ η v Cρ Cp hη hv
 rw [actual_first_variation_zero (T:=T) hd b0l b1u h η v hη hv jet] at E
 exact E
#print axioms radius_jet
#print axioms endpoint_right
#print axioms actual_stationary_annulus
end AdS5CFT4.Moduli.ElectricAnnulus
