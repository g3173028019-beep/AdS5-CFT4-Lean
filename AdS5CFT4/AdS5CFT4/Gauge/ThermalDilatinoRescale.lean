import AdS5CFT4.Gauge.ThermalDilatinoOperator
/-! Actual volume/spin rescaling of the original static Dirac wave.
Define the inverse fourth root by two square roots, with positive
exterior lapse. Its ordinary derivative cancels the actual spin
connection, retaining all three boundary spatial warp terms. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Matrix Complex AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Moduli.Black (lapse lapseD lapse_derivative)
open RNDirac (gamma)

def outer(L r:ℝ):ℝ:=(Real.sqrt (L/r))^3
def fourth(f:ℝ):ℝ:=Real.sqrt (Real.sqrt f)
def rescale(L H r:ℝ):ℝ:=outer L r/fourth (lapse L H r)

theorem fourth_pos {f:ℝ}(hf:0<f):0<fourth f:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hf)
theorem outer_pos {L r:ℝ}(hl:0<L)(hr:0<r):0<outer L r:=by unfold outer;positivity
theorem rescale_pos {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):0<rescale L H r:=
  div_pos (outer_pos hl (hh.trans hr)) (fourth_pos (exterior_positive hl hh hr))

theorem outer_jet {L r:ℝ}(hl:0<L)(hr:0<r):
    HasDerivAt (outer L) (-3/(2*r)*outer L r) r:=by
  have A:HasDerivAt (fun t:ℝ=>L/t) (-L/r^2) r:=by
    apply ((hasDerivAt_const r L).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv;ring
  have C:0<Real.sqrt (L/r):=Real.sqrt_pos.mpr (div_pos hl hr)
  have E:(Real.sqrt (L/r))^2=L/r:=Real.sq_sqrt (div_nonneg hl.le hr.le)
  unfold outer
  apply ((A.sqrt (div_pos hl hr).ne').pow 3).congr_deriv
  norm_num
  field_simp [hr.ne',C.ne']
  rw [E];field_simp [hr.ne'] <;>ring

theorem fourth_jet {f D r:ℝ}{F:ℝ→ℝ}(hf:0<f)(h:F r=f)(A:HasDerivAt F D r):
    HasDerivAt (fun t=>fourth (F t)) (D/(4*f)*fourth f) r:=by
  have C:0<Real.sqrt f:=Real.sqrt_pos.mpr hf
  have T:0<fourth f:=fourth_pos hf
  have E:(Real.sqrt f)^2=f:=Real.sq_sqrt hf.le
  have G:(fourth f)^2=Real.sqrt f:=Real.sq_sqrt C.le
  have B:=((A.sqrt (by rw [h];exact hf.ne')).sqrt (by rw [h];exact C.ne'))
  unfold fourth at ⊢
  apply B.congr_deriv
  rw [h]
  change D/(2*Real.sqrt f)/(2*Real.sqrt (Real.sqrt f))=_
  field_simp [hf.ne',C.ne',T.ne']
  change D*4*f=D*2^2*(Real.sqrt f)*(fourth f)^2
  rw [G]
  nlinarith [congrArg (fun t:ℝ=>D*4*t) E]

theorem rescale_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    HasDerivAt (rescale L H)
      ((-3/(2*r)-lapseD L H r/(4*lapse L H r))*rescale L H r) r:=by
  have hf:=exterior_positive hl hh hr
  have A:=outer_jet hl (hh.trans hr)
  have B:=fourth_jet hf rfl (lapse_derivative L H (hh.trans hr))
  unfold rescale
  apply (A.fun_div B (fourth_pos hf).ne').congr_deriv
  field_simp [(hh.trans hr).ne',hf.ne',(fourth_pos hf).ne'] <;>ring

/-- Actual ordinary components ψ=Rχ, dψ=R′χ+Rχ′.
The original matrix Dirac residual is exactly R times the
rescaled physical equation; no omitted connection term. -/
theorem rescaled_operator {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)
    (m:ℝ)(χ dχ:Spin→ℂ):
    rawRadial L (lapse L H r) r (lapseD L H r) m
      ((rescale L H r:ℂ) • χ)
      ((((-3/(2*r)-lapseD L H r/(4*lapse L H r))*rescale L H r:ℝ):ℂ) • χ+
        (rescale L H r:ℂ) • dχ)
    =(rescale L H r:ℂ) • ((Real.sqrt (lapse L H r):ℂ) • (gamma 0*ᵥdχ)-(m:ℂ) • χ):=by
  have hf:=exterior_positive hl hh hr
  have rp:=hh.trans hr
  rw [actual_radial_operator hl hf rp]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_sub,smul_smul,sub_eq_add_neg]
  have E: (Real.sqrt (lapse L H r):ℂ) *
      (((-3/(2*r)-lapseD L H r/(4*lapse L H r))*rescale L H r:ℝ):ℂ)+
      ((lapseD L H r/(4*Real.sqrt (lapse L H r))+3*Real.sqrt (lapse L H r)/(2*r):ℝ):ℂ)*(rescale L H r:ℂ)=0:=by
    exact_mod_cast (show Real.sqrt (lapse L H r)*((-3/(2*r)-lapseD L H r/(4*lapse L H r))*rescale L H r)+
      (lapseD L H r/(4*Real.sqrt (lapse L H r))+3*Real.sqrt (lapse L H r)/(2*r))*rescale L H r=0 by
        have S:0<Real.sqrt (lapse L H r):=Real.sqrt_pos.mpr hf
        have W:Real.sqrt (lapse L H r)^2=lapse L H r:=Real.sq_sqrt hf.le
        field_simp [rp.ne',hf.ne',S.ne']
        rw [W]
        ring)
  have E': (Real.sqrt (lapse L H r):ℂ) *
      (((-3/(2*r)-lapseD L H r/(4*lapse L H r))*rescale L H r:ℝ):ℂ)=
      -(((lapseD L H r/(4*Real.sqrt (lapse L H r))+3*Real.sqrt (lapse L H r)/(2*r):ℝ):ℂ)*(rescale L H r:ℂ)):=by
    linear_combination E
  simp only [sub_eq_add_neg] at E'
  rw [E']
  simp only [neg_smul,smul_neg,smul_smul]
  module
#print axioms outer_jet
#print axioms fourth_jet
#print axioms rescale_jet
#print axioms rescaled_operator
end AdS5CFT4.Gauge.ThermalDilatino
