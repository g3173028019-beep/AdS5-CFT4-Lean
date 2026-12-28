import AdS5CFT4.Perturbative.QSCShiftedComplexPower

/-! Two-term power asymptotics of an actual QSC matrix
element imply its leading finite-difference readout.
The same subleading amplitude on the two fixed shifts
is essential and cancels; no inference of derivatives
from a mere leading asymptotic equivalence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def rawNormalized(f:ℂ→ℂ)(s h:ℂ)(t:ℝ):ℂ:=f ((t:ℂ)+h)/((t:ℂ)+h)^s
def shiftNormalized(f:ℂ→ℂ)(s h:ℂ)(t:ℝ):ℂ:=f ((t:ℂ)+h)/(t:ℂ)^s

def RawJet(f:ℂ→ℂ)(s A B h:ℂ):Prop:=
  Tendsto (fun t:ℝ=>(t:ℂ)*(rawNormalized f s h t-A)) atTop (𝓝 B)

theorem normalized_mul_factor(f:ℂ→ℂ)(s h:ℂ){t:ℝ}(T:0<t)(U:(t:ℂ)+h≠0):
    rawNormalized f s h t*powerFactor s h t=shiftNormalized f s h t:=by
  have Z:((t:ℂ)^s)≠0:=cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr T.ne'))
  have J:(((t:ℂ)+h)^s)≠0:=cpow_ne_zero_iff.mpr (Or.inl U)
  have P:powerFactor s h t≠0:=by
    intro C
    rw [powerFactor_identity s h T,C,mul_zero] at J
    exact J rfl
  unfold rawNormalized shiftNormalized
  rw [powerFactor_identity s h T]
  field_simp [P,Z]

theorem true_shifted_jet(f:ℂ→ℂ)(s A B h:ℂ)(J:RawJet f s A B h):
    Tendsto (fun t:ℝ=>(t:ℂ)*(shiftNormalized f s h t-A)) atTop (𝓝 (B+s*h*A)):=by
  have K:RawJet f s A B h:=J
  have L:=(show Tendsto (fun t:ℝ=>(t:ℂ)*(rawNormalized f s h t-A)) atTop (𝓝 B) from K).mul
    (powerFactor_limit s h)
  have E:=(powerFactor_jet s h).mul_const A
  have H:=L.add E
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-h.re))] with t T
  have T0:0<t:=lt_of_le_of_lt (le_max_left _ _) T
  have U:(t:ℂ)+h≠0:=by
    intro E'
    have C:=congrArg Complex.re E'
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at C
    linarith [lt_of_le_of_lt (le_max_right 0 (-h.re)) T]
  rw [←normalized_mul_factor f s h T0 U]
  ring

theorem shift_leading_of_jet(f:ℂ→ℂ)(s A B h:ℂ)(J:RawJet f s A B h):
    Tendsto (shiftNormalized f s h) atTop (𝓝 A):=by
  have E:Tendsto (fun t:ℝ=>(t:ℂ)⁻¹) atTop (𝓝 (0:ℂ)):=by
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).ofReal
  have H:=(true_shifted_jet f s A B h J).mul E
  have K:=H.add (tendsto_const_nhds (x:=A))
  have C:Tendsto (fun t:ℝ=>(t:ℂ)*(shiftNormalized f s h t-A)*(t:ℂ)⁻¹+A) atTop (𝓝 A):=by
    simpa using K
  apply C.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
  have N:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.ne'
  field_simp [N] <;> ring

theorem physical_half_difference(f:ℂ→ℂ)(s A B:ℂ)
    (P:RawJet f s A B (I/2))(M:RawJet f s A B (-I/2)):
    Tendsto (fun t:ℝ=>(t:ℂ)*(shiftNormalized f s (I/2) t-shiftNormalized f s (-I/2) t))
      atTop (𝓝 (I*s*A)):=by
  have H:=(true_shifted_jet f s A B (I/2) P).sub (true_shifted_jet f s A B (-I/2) M)
  rw [show (B+s*(I/2)*A)-(B+s*(-I/2)*A)=I*s*A by ring] at H
  apply H.congr'
  filter_upwards with t
  ring

#print axioms true_shifted_jet
#print axioms physical_half_difference
end AdS5CFT4.Perturbative.QSC.MixedQ
