import AdS5CFT4.Moduli.LLMWaveScalarKG
import AdS5CFT4.Moduli.LLMCausalTime
/-! Bind the separated scalar to the actual positive-height
droplet profiles. Vφ on the real radial ray is precisely
the source-convolution azimuth coefficient rV_y, not a freely
chosen potential. Full polar symmetry is the assumption that
allows the same radial coefficients around all angles. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Real Set MeasureTheory Matrix
open scoped Matrix
open HalfPlane (fieldY fieldX)
open Causal (strict_warp_range true_connection_strict)

def dropletA(D:Set ℂ)(r y:ℝ):ℝ:=hInv y (zfield D (r:ℂ) y)
def dropletP(D:Set ℂ)(r y:ℝ):ℝ:=spherePlus y (zfield D (r:ℂ) y)
def dropletM(D:Set ℂ)(r y:ℝ):ℝ:=sphereMinus y (zfield D (r:ℂ) y)
def dropletV(D:Set ℂ)(r y:ℝ):ℝ:=r*fieldY D (r:ℂ) y

theorem actual_radial_source_azimuth {D:Set ℂ}(dm:MeasurableSet D)(r y:ℝ):
    dropletV D r y=∫p in D,r*VY (r-p.re) (-p.im) y:=by
  unfold dropletV fieldY
  rw [←integral_const_mul,←integral_indicator (seen_meas dm (r:ℂ)),←integral_indicator dm]
  rw [←integral_sub_left_eq_self ((seen D (r:ℂ)).indicator (fun p=>r*VY p.re p.im y)) volume (r:ℂ)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp:p∈D
  · rw [indicator_of_mem (show (r:ℂ)-p∈seen D (r:ℂ) from by simpa [seen] using hp),indicator_of_mem hp]
    simp [Complex.sub_re,Complex.sub_im]
  · rw [indicator_of_notMem (show (r:ℂ)-p∉seen D (r:ℂ) from by simpa [seen] using hp),indicator_of_notMem hp]

theorem droplet_warps {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)(r:ℝ){y:ℝ}
    (yp:0<y):0<dropletA D r y ∧ 0<dropletP D r y ∧ 0<dropletM D r y ∧
      dropletP D r y*dropletM D r y=y^2:=by
  obtain ⟨l,u⟩:=strict_warp_range dm dp df (r:ℂ) yp
  exact physical_warp_pos yp l u

theorem axisymmetric_clock_weight {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    {r y:ℝ}(rp:0<r)(yp:0<y):
    (dropletA D r y)⁻¹^2-(dropletV D r y)^2/r^2>0:=by
  have H:=true_connection_strict dm dp df (r:ℂ) yp
  unfold dropletV
  rw [mul_pow,show r^2*fieldY D (r:ℂ) y^2/r^2=fieldY D (r:ℂ) y^2 by field_simp [rp.ne']]
  unfold dropletA
  nlinarith [sq_nonneg (fieldX D (r:ℂ) y)]

theorem m0_positive_frequency {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    {r y:ℝ}(rp:0<r)(yp:0<y){ω:ℝ}(wn:ω≠0):
    0<frequencyPotential (dropletA D r y) r (dropletV D r y) ω 0:=by
  have h:=axisymmetric_clock_weight dm dp df rp yp
  have H:0<dropletA D r y:=(droplet_warps dm dp df r yp).1
  have E:frequencyPotential (dropletA D r y) r (dropletV D r y) ω 0=
      ω^2*((dropletA D r y)⁻¹^2-(dropletV D r y)^2/r^2):=by
    unfold frequencyPotential
    field_simp [H.ne',rp.ne'] <;>ring
  rw [E]
  exact mul_pos (sq_pos_of_ne_zero wn) h

theorem droplet_scalar_KG {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    (C E:AngularChart)(ω m lp lm:ℝ)(u:Radial)(Y Z:AngularField)(t φ r y:ℝ)(p q:Point3)
    (rp:0<r)(yp:0<y)
    (hr:∀r y,DifferentiableAt ℝ (fun x=>u x y) r)
    (hy:∀r y,DifferentiableAt ℝ (u r) y)
    (hY:∀p j,DifferentiableAt ℝ (fun s=>Y (Function.update p j s)) (p j))
    (hZ:∀q j,DifferentiableAt ℝ (fun s=>Z (Function.update q j s)) (q j))
    {urr uyy:ℂ}(hrr:HasDerivAt (fun s=>radialD u s y) urr r)(hyy:HasDerivAt (heightD u r) uyy y)
    (eY:angularLB C Y p= -(lp*(lp+2):ℝ)*Y p)
    (eZ:angularLB E Z q= -(lm*(lm+2):ℝ)*Z q):
    scalarKG (dropletA D) (dropletV D) (dropletP D) (dropletM D) C E
      (factorField (mode ω m u) Y Z) t φ r y p q=
      (dropletA D r y:ℂ)*phase ω m t φ*(Y p*Z q)*
      fullJet (dropletA D r y) r y (dropletV D r y) (dropletP D r y) (dropletM D r y)
        ω m lp lm (u r y) (radialD u r y) (heightD u r y) urr uyy:=by
  obtain ⟨_,pp,mp,_⟩:=droplet_warps dm dp df r yp
  exact separated_scalar_KG _ _ _ _ C E ω m lp lm u Y Z t φ r y p q rp yp
    (fun r y _ yp=>(droplet_warps dm dp df r yp).1)
    (fun r y _ yp=>(droplet_warps dm dp df r yp).2.2.2)
    pp mp hr hy hY hZ hrr hyy eY eZ

#print axioms actual_radial_source_azimuth
#print axioms m0_positive_frequency
#print axioms droplet_scalar_KG
end AdS5CFT4.Moduli.LLM.Wave
