import AdS5CFT4.Moduli.D3BlackThermal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! Stationary heavy quark in the *ingoing* regular black-D3 geometry.
An exact string embedding is normalized at the conformal boundary and
smooth across the future background horizon. Compute the literal
induced tensor and the conserved Noether flux from its square root. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing
open Matrix Finset Filter Real Black
open scoped Topology
def B(L r:ℝ):ℝ:=r^2/L^2
def vel(β:ℝ):Black.Ix→ℝ
 | .v=>1 | .r=>0 | .x i=>if i=0 then β else 0
def radial(q:ℝ):Black.Ix→ℝ
 | .v=>0 | .r=>1 | .x i=>if i=0 then q else 0
def G(L H r:ℝ)(U V:Black.Ix→ℝ):ℝ:=
  sum5 (fun i↦sum5 (fun j↦metric L r (lapse L H r) i j*U i*V j))
def induced(L H r β q:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  fun i j↦G L H r (![vel β,radial q] i) (![vel β,radial q] j)
theorem genuine(L H r β q:ℝ):
    induced L H r β q=!![-lapse L H r+B L r*β^2,1+B L r*β*q;1+B L r*β*q,B L r*q^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;> simp [induced,G,sum5,metric,vel,radial,B,Fin.sum_univ_succ] <;>ring
def radicand(L H r β q:ℝ):ℝ:=1+2*B L r*β*q+B L r*lapse L H r*q^2
theorem determinant(L H r β q:ℝ):-(induced L H r β q).det=radicand L H r β q:=by
  rw [genuine,Matrix.det_fin_two_of,radicand];ring
def tensionlessArea(L H r β q:ℝ):ℝ:=sqrt (-(induced L H r β q).det)
def momentum(L H r β q:ℝ):ℝ:=(B L r*β+B L r*lapse L H r*q)/sqrt (radicand L H r β q)
theorem true_momentum(L H r β q:ℝ)(reg:0<radicand L H r β q):
    HasDerivAt (tensionlessArea L H r β) (momentum L H r β q) q:=by
  have ds:HasDerivAt (radicand L H r β) (2*B L r*β+2*B L r*lapse L H r*q) q:=by
    unfold radicand
    convert (((hasDerivAt_id q).const_mul (2*B L r*β)).const_add 1).add
      (((hasDerivAt_id q).pow 2).const_mul (B L r*lapse L H r)) using 1
    · rfl
    · simp;ring
  have e:(tensionlessArea L H r β)=fun p↦sqrt (radicand L H r β p):=by funext p;rw [tensionlessArea,determinant]
  rw [e];apply (ds.sqrt reg.ne').congr_deriv;unfold momentum;ring
def slope(L H β r:ℝ):ℝ:= -β*L^2/(r^2+H^2)
def shift(L H β r:ℝ):ℝ:=β*L^2/H*(Real.pi/2-arctan (r/H))
def embedding(L H β v r:ℝ):ℝ:=β*v+shift L H β r
theorem real_slope(L H β r:ℝ)(hH:0<H):HasDerivAt (shift L H β) (slope L H β r) r:=by
  have d:=((((hasDerivAt_id r).div_const H).arctan).const_sub (Real.pi/2)).const_mul (β*L^2/H)
  apply d.congr_deriv;unfold slope
  have ne:r^2+H^2≠0:=by positivity
  have po:0<1+(r/H)^2:=by positivity
  simp;field_simp;ring
theorem at_boundary(L β:ℝ){H:ℝ}(hH:0<H)(v:ℝ):
    Tendsto (embedding L H β v) atTop (𝓝 (β*v)):=by
  have t:=Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have d:=t.comp (tendsto_id.atTop_div_const hH)
  change Tendsto (fun r:ℝ↦β*v+β*L^2/H*(Real.pi/2-arctan (r/H))) atTop (𝓝 (β*v))
  simpa [Function.comp_def] using
    ((d.const_sub (Real.pi/2)).const_mul (β*L^2/H)).const_add (β*v)
theorem regular {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:0<r)(β:ℝ):
    radicand L H r β (slope L H β r)=1-β^2 ∧
    B L r*β+B L r*lapse L H r*slope L H β r=β*H^2/L^2:=by
  have ne:r^2+H^2≠0:=by positivity
  unfold radicand slope B lapse;constructor <;>field_simp <;>ring
theorem steady_flux {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:0<r)(β:ℝ):
    momentum L H r β (slope L H β r)=β*H^2/(L^2*sqrt (1-β^2)):=by
  rw [momentum,(regular hL hH hr β).1,(regular hL hH hr β).2];ring
theorem stationary_motion {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:0<r)(β:ℝ):
    deriv (fun u↦momentum L H u β (slope L H β u)) r=0:=by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const r (β*H^2/(L^2*sqrt (1-β^2)))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with u hu;exact steady_flux hL hH hu β
#print axioms true_momentum
#print axioms real_slope
#print axioms stationary_motion
end AdS5CFT4.Moduli.Trailing
