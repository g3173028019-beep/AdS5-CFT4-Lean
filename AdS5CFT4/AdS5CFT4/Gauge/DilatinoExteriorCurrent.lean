import AdS5CFT4.Gauge.DilatinoPoleHorizon
import AdS5CFT4.Gauge.KIScalarAllWork
/-! Physical neutral dilatino exterior, using the literal already
derived EF Clifford operator. The real k and real helicity are
essential: complex pole-skipping momentum is not in this statement.
s=-iω is the boundary time growth convention. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Set Filter Matrix AdS5CFT4.SUSY.SchurKK
open DilatinoPole
open AdS5CFT4.Moduli.Black (lapse lapseD lapse_derivative)
open scoped Topology ComplexConjugate
def sq (z:ℂ):ℝ:=z.re^2+z.im^2
theorem sq_nonneg (z:ℂ):0≤sq z:=by unfold sq;positivity
theorem sq_zero {z:ℂ}(h:sq z=0):z=0:=by
  apply Complex.ext <;> simp only [zero_re,zero_im]
  · exact sq_eq_zero_iff.mp (by unfold sq at h;nlinarith [_root_.sq_nonneg z.im])
  · exact sq_eq_zero_iff.mp (by unfold sq at h;nlinarith [_root_.sq_nonneg z.re])
/-- Here p,q are coefficients of the exact two true EF spinor
polarizations, not gauge-field variables. -/
structure Mode(L H m k e:ℝ)(s:ℂ) where
  p : ℝ→ℂ
  q : ℝ→ℂ
  dp : ℝ→ℂ
  dq : ℝ→ℂ
  jp : ∀r>H,HasDerivAt p (dp r) r
  jq : ∀r>H,HasDerivAt q (dq r) r
  equation : ∀r>H,
    reduced L (lapse L H r) r (lapseD L H r) m (Complex.I*s) (k:ℂ)
      (polar (e:ℂ) (p r) (q r)) (polar (e:ℂ) (dp r) (dq r))=0
theorem rows {L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s){r:ℝ}(hr:H<r):
    M.dq r=((m:ℂ)-Complex.I*(e*k*L/r:ℝ))*M.p r ∧
    (lapse L H r:ℂ)*M.dp r=((m:ℂ)+Complex.I*(e*k*L/r:ℝ))*M.q r-
      ((lapseD L H r/2:ℝ)+2*s)*M.p r:=by
  have he:(e:ℂ)^2=1:=by exact_mod_cast E
  obtain ⟨P,Q⟩:=(actual_equations_iff L (lapse L H r) r (lapseD L H r) m
    (Complex.I*s) (k:ℂ) (M.p r) (M.q r) (M.dp r) (M.dq r) he).mp (M.equation r hr)
  unfold rowP at P;unfold rowM at Q
  rw [show 2*Complex.I*(Complex.I*s)= -2*s by rw [←mul_assoc,show 2*Complex.I*Complex.I=2*(Complex.I*Complex.I) by ring,Complex.I_mul_I];ring] at Q
  push_cast at P Q ⊢
  constructor
  · linear_combination P
  · linear_combination Q
theorem sq_jet{z:ℝ→ℂ}{d:ℂ}{r:ℝ}(J:HasDerivAt z d r):
    HasDerivAt (fun t=>sq (z t)) (2*(z r).re*d.re+2*(z r).im*d.im) r:=by
  have A:=reCLM.hasFDerivAt.comp_hasDerivAt r J
  have B:=imCLM.hasFDerivAt.comp_hasDerivAt r J
  change HasDerivAt (fun t=>(z t).re) d.re r at A
  change HasDerivAt (fun t=>(z t).im) d.im r at B
  unfold sq
  convert (A.pow 2).add (B.pow 2) using 1 <;>ring
def flux{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)(r:ℝ):ℝ:=
  lapse L H r*sq (M.p r)-sq (M.q r)
theorem flux_jet{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)
    (hp:0<H){r:ℝ}(hr:H<r):
    HasDerivAt (flux M) (-4*s.re*sq (M.p r)) r:=by
  obtain ⟨A,B⟩:=rows E M hr
  have D:=((lapse_derivative L H (hp.trans hr)).mul (sq_jet (M.jp r hr))).sub (sq_jet (M.jq r hr))
  have Ar:=congrArg Complex.re A;have Ai:=congrArg Complex.im A
  have Br:=congrArg Complex.re B;have Bi:=congrArg Complex.im B
  simp only [mul_re,mul_im,sub_re,sub_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,
    zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero] at Ar Ai Br Bi
  norm_num at Br Bi
  apply D.congr_deriv
  unfold sq
  linear_combination 2*(M.p r).re*Br+2*(M.p r).im*Bi-2*(M.q r).re*Ar-2*(M.q r).im*Ai
#print axioms rows
#print axioms flux_jet
end AdS5CFT4.Gauge.DilatinoExterior
