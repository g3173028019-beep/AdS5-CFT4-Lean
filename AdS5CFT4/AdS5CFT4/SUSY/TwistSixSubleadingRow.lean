import AdS5CFT4.SUSY.TwistFourQuantumDescendant
import AdS5CFT4.SUSY.TwistSixRegularPieces

/-! # The second opposite-channel double logarithm at one loop
Combine the true mixed twist-six singlet weights with the fixed-V
subleading term of the old twist-four determinant. All other terms are
shown to have analytic single-log or regular coefficients at V=0. -/
open Real
noncomputable section
namespace AdS5CFT4.SUSY.MixedCross
open OneLoopLC MixedCut MixedDesc

def T (V:ℝ):=6*(V^2+4*V+1)/(1-V)^6
def Q (V:ℝ):=18*(1-V^2)/(1-V)^6
def dT (V:ℝ):=6*((2*V+4)*(1-V)+6*(V^2+4*V+1))/(1-V)^7
def dQ (V:ℝ):=18*((-2*V)*(1-V)+6*(1-V^2))/(1-V)^7
def k (V:ℝ):=1/(1-V)^2+3/(2*(1-V))
def row2 (V:ℝ):=12*(50*V^3+313*V^2+178*V+5)/(1-V)^8
def row1 (V:ℝ):=(-B (1-V)-R (1-V)*log (1-V))/(1-V)^8+
    (2*T V+V*dQ V)/(1-V)+k V*Q V-lowlog (1-V)/(5*(1-V)^7)
def row0 (V:ℝ):=(S (1-V)+R (1-V)*(center-dil V))/(1-V)^8+
    Q V/(1-V)-lowsub (1-V)/(5*(1-V)^7)

theorem split (V:ℝ):obs V=T V*(log V)^2+Q V*log V:=by unfold obs T Q;ring
theorem dt {V:ℝ}(h:V<1):HasDerivAt T (dT V) V:=by
  have I:=hasDerivAt_id V
  have N:=((((I.pow 2).add (I.const_mul 4)).add_const 1).const_mul 6)
  have D:=((I.const_sub 1).pow 6)
  apply (N.div D (by change (1-V)^6≠0;positivity [sub_pos.mpr h])).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply,Function.comp_apply,id_eq];unfold dT
  field_simp [(sub_pos.mpr h).ne'];ring
theorem dq {V:ℝ}(h:V<1):HasDerivAt Q (dQ V) V:=by
  have I:=hasDerivAt_id V
  have N:=(((I.pow 2).const_sub 1).const_mul 18)
  apply (N.div ((I.const_sub 1).pow 6) (by change (1-V)^6≠0;positivity [sub_pos.mpr h])).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply,Function.comp_apply,id_eq];unfold dQ
  field_simp [(sub_pos.mpr h).ne'];ring

theorem chain {V:ℝ}(v:0<V)(h:V<1):deriv MixedDesc.base (1-V)=
    -(dT V*log V^2+2*T V*log V/V+dQ V*log V+Q V/V):=by
  have L:=Real.hasDerivAt_log v.ne'
  have C:=((dt h).mul (L.pow 2)).add ((dq h).mul L)
  have K:HasDerivAt obs (dT V*log V^2+2*T V*log V/V+dQ V*log V+Q V/V) V:=by
    rw [show obs=(fun y↦T y*(log y)^2+Q y*log y) from funext split]
    apply C.congr_deriv;simp only [Pi.pow_apply];ring
  have J:HasDerivAt obs (dT V*log V^2+2*T V*log V/V+dQ V*log V+Q V/V) (1-(1-V)):=by rw [sub_sub_cancel];exact K
  have D:HasDerivAt MixedDesc.base ((dT V*log V^2+2*T V*log V/V+dQ V*log V+Q V/V)*(-1)) (1-V):=J.comp (1-V) ((hasDerivAt_id (1-V)).const_sub 1)
  exact D.deriv.trans (by ring)

theorem combined {V:ℝ}(v:0<V)(h:V<1):
    sum6 (1-V)+shift V=row2 V*log V^2+row1 V*log V+row0 V:=by
  rw [primary_form v h];unfold shift;rw [chain v h,low_form v h,split]
  unfold row2 row1 row0 k A T Q dT dQ
  field_simp [(sub_pos.mpr h).ne',v.ne'];ring

theorem regular :AnalyticAt ℝ row1 0 ∧ AnalyticAt ℝ row0 0:=by
  have P:=primary_regular
  have P1:=P.1;have P0:=P.2
  constructor
  · unfold row1 T dQ k Q lowlog
    fun_prop (disch:=norm_num)
  · unfold row0 Q lowsub pfx OneLoopLC.seq
    fun_prop (disch:=norm_num)

#print axioms combined
#print axioms regular
end AdS5CFT4.SUSY.MixedCross
