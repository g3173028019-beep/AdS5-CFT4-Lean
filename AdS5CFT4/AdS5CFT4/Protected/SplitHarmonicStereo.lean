import AdS5CFT4.Protected.SplitHarmonicKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Actual radial stereographic projection from positive
R⁴ radius to the polar coordinate t∈(−1,1) of S⁴.
The factor (1−t²) of the boundary harmonic measure is
derived by the real Jacobian, not imported as a formal
angular averaging prescription. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set MeasureTheory
def stereo(r:ℝ):ℝ:=(1-r^2)/(1+r^2)
lemma stereo_range(r:ℝ)(hr:0<r):stereo r∈Ioo (-1) 1:=by
  unfold stereo
  constructor
  · apply (lt_div_iff₀ (by positivity:0<1+r^2)).2
    linarith
  · apply (div_lt_iff₀ (by positivity:0<1+r^2)).2
    nlinarith [sq_pos_of_pos hr]
lemma stereo_image:stereo '' Ioi 0=Ioo (-1) 1:=by
  ext t
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact stereo_range r hr
  · intro ht
    have D:0<1+t:=by linarith [ht.1]
    have N:0<1-t:=by linarith [ht.2]
    refine ⟨Real.sqrt ((1-t)/(1+t)),Real.sqrt_pos.mpr (div_pos N D),?_⟩
    unfold stereo
    rw [Real.sq_sqrt (div_nonneg N.le D.le)]
    field_simp [D.ne',show 0<1+(1-t)/(1+t) by positivity]
    ring
lemma stereo_inj:InjOn stereo (Ioi 0):=by
  intro r hr s hs E
  unfold stereo at E
  have H:0<r:=hr
  have J:0<s:=hs
  have Q:1+r^2≠0:=by positivity
  have R:1+s^2≠0:=by positivity
  field_simp [Q,R] at E
  have T:r^2=s^2:=by nlinarith [E]
  nlinarith [sq_nonneg (r-s)]
lemma stereo_jet(r:ℝ):
    HasDerivAt stereo (-4*r/(1+r^2)^2) r:=by
  have A:=((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_pow 2 r))
  have B:=((hasDerivAt_pow 2 r).const_add 1)
  convert A.div B (by positivity) using 1
  · ext x;unfold stereo;simp
  · simp;ring
lemma stereo_jac(r:ℝ)(hr:0<r):
    r^3/(1+r^2)^4=(1/16:ℝ)*|-4*r/(1+r^2)^2| *(1-(stereo r)^2):=by
  unfold stereo
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(4:ℝ)),abs_of_pos hr,abs_of_pos (by positivity:0<(1+r^2)^2)]
  field_simp [show 0<1+r^2 by positivity]
  ring
def D(u t:ℝ):ℝ:=Real.cosh u+Real.sinh u*t
lemma D_stereo(u r:ℝ):
    D u (stereo r)=((Real.exp u)^2+r^2)/(Real.exp u*(1+r^2)):=by
  unfold D stereo
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  field_simp [show 0<Real.exp u by positivity,show 0<1+r^2 by positivity]
  ring
lemma D_pos(u t:ℝ)(ht:‖t‖≤1):0<D u t:=by
  have H:|t|≤1:=by simpa [Real.norm_eq_abs] using ht
  have J:=abs_le.mp H
  unfold D
  rw [Real.cosh_eq,Real.sinh_eq]
  have R:0<Real.exp u:=Real.exp_pos _
  have S:0<Real.exp (-u):=Real.exp_pos _
  calc _=Real.exp u*(1+t)/2+Real.exp (-u)*(1-t)/2:=by ring
       _>0:=by
         by_cases E:t<1
         · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg R.le (by linarith [J.1])) (by norm_num)) (div_pos (mul_pos S (by linarith)) (by norm_num))
         · have F:t=1:=le_antisymm J.2 (le_of_not_gt E)
           rw [F];norm_num;exact R
#print axioms stereo_image
#print axioms stereo_jet
#print axioms stereo_jac
#print axioms D_stereo
end AdS5CFT4.Protected.SplitH
