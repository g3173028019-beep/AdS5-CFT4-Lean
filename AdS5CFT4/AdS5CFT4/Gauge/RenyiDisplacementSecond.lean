import AdS5CFT4.Gauge.RenyiDisplacementReplica
/-! Second order *actual* replica perturbation, with δ=x_n²−1.
Extract the exact horizon Frobenius factor. The selected
regular Taylor coefficients of W are simple polynomials; use
ordinary verified first/second δ-derivatives of the original
reduced tensor operator, not only a formal parameter expansion.
The full nonlinear-in-n boundary value problem is not asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real

def W(δ t:ℝ):ℝ:=1-δ*t/4+δ^2*(15*t/16+9*t^2/64)
def WD(δ t:ℝ):ℝ:= -δ/4+δ^2*(15/16+9*t/32)
def WDD(δ:ℝ):ℝ:=δ^2*9/32
lemma W_jet(δ t:ℝ):HasDerivAt (W δ) (WD δ t) t:=by
  have T:=hasDerivAt_id t
  have A:=((T.const_mul δ).div_const 4).const_sub 1
  have B:=(((T.const_mul 15).div_const 16).add (((T.pow 2).const_mul 9).div_const 64)).const_mul (δ^2)
  have J:=A.add B
  unfold W
  apply J.congr_deriv
  unfold WD
  norm_num [id_eq]
  ring
lemma WD_jet(δ t:ℝ):HasDerivAt (WD δ) (WDD δ) t:=by
  have T:=hasDerivAt_id t
  have A:=((((T.const_mul 9).div_const 32).const_add (15/16)).const_mul (δ^2)).const_add (-δ/4)
  apply A.congr_deriv
  unfold WDD
  norm_num <;>ring
lemma sTaylor:Jet2 (fun δ:ℝ=>1+δ) 1 1 0:=by
  convert Jet2.polynomial 1 1 0 using 1 <;>funext δ <;>ring
lemma factorTaylor(t:ℝ):Jet2 (fun δ=>tempFactor (1+δ) t) 1 (1+t) 0:=by
  convert Jet2.polynomial 1 (1+t) 0 using 1
  funext δ;unfold tempFactor;ring
lemma slopeFactorTaylor(t:ℝ):Jet2 (fun δ:ℝ=>1+δ+δ*t^2) 1 (1+t^2) 0:=by
  convert Jet2.polynomial 1 (1+t^2) 0 using 1
  funext δ;ring

lemma A_taylor(t:ℝ):Jet2 (fun δ=>redA (1+δ) t)
    (4*t*(1-t)^2) (8*t*(1-t)^2*(1+t)) (4*t*(1-t)^2*(1+t)^2):=by
  have H:=((factorTaylor t).sq).smul (4*t*(1-t)^2)
  convert H using 1 <;>try ring
  funext δ;unfold redA;ring
lemma B_taylor(t:ℝ):Jet2 (fun δ=>redB (1+δ) (exponent δ) t)
    (4*(t-1)*(t+1)) (2*(t-1)*(6*t^2+3*t+4)) ((t-1)*(16*t^3+15*t+8)/2):=by
  have F:=factorTaylor t
  have H:=((F.mul ((slopeFactorTaylor t).add ((F.mul actual_exponent_jet).smul (2*t)))).smul (-4*(1-t)))
  convert H using 1 <;>try ring
  funext δ;unfold redB;ring
lemma C_taylor(t:ℝ):Jet2 (fun δ=>redC (1+δ) (exponent δ) t)
    0 ((t-1)*(t+1)) ((t-1)*(4*t^2-8*t-7)/4):=by
  have F:=factorTaylor t
  have E:=actual_exponent_jet
  have A:=(((F.sq.mul E).mul (E.sub (Jet2.constant 1))).smul (4*t))
  have B:=(((F.mul (slopeFactorTaylor t)).mul E).smul 4)
  have C:=(sTaylor.add (F.smul (1-t)))
  have H:=(A.add B).sub C
  convert H using 1 <;>try ring
  funext δ;unfold redC;ring
lemma W_taylor(t:ℝ):Jet2 (fun δ=>W δ t) 1 (-t/4) (15*t/16+9*t^2/64):=by
  convert Jet2.polynomial 1 (-t/4) (15*t/16+9*t^2/64) using 1
  funext δ;unfold W;ring
lemma WD_taylor(t:ℝ):Jet2 (fun δ=>WD δ t) 0 (-1/4) (15/16+9*t/32):=by
  convert Jet2.polynomial 0 (-1/4) (15/16+9*t/32) using 1
  funext δ;unfold WD;ring
lemma WDD_taylor:Jet2 WDD 0 0 (9/32):=by
  convert Jet2.polynomial 0 0 (9/32) using 1
  funext δ;unfold WDD;ring

def actualResidual(t δ:ℝ):ℝ:=reduced (1+δ) (exponent δ) t (W δ t) (WD δ t) (WDD δ)
theorem physical_second_order_solution(t:ℝ):Jet2 (actualResidual t) 0 0 0:=by
  have A:=(A_taylor t).mul WDD_taylor
  have B:=(B_taylor t).mul (WD_taylor t)
  have C:=(C_taylor t).mul (W_taylor t)
  convert (A.add B).add C using 1 <;>try ring
  rfl

/-- Actual extracted regular factor has a unit UV source and is
an ordinary polynomial in radial t even at the bolt. Thus
these perturbative orders have the stipulated regular
Frobenius branch, not hidden divergent homogeneous modes. -/
theorem exact_unit_source(δ:ℝ):W δ 0=1:=by simp [W]
theorem regular_bolt_coefficients(δ:ℝ):
    W δ 1=1-δ/4+δ^2*(69/64) ∧ WD δ 1= -δ/4+δ^2*(39/32):=by
  unfold W WD
  constructor <;>ring
#print axioms W_jet
#print axioms physical_second_order_solution
#print axioms regular_bolt_coefficients
end AdS5CFT4.Gauge.RenyiDisplacement
