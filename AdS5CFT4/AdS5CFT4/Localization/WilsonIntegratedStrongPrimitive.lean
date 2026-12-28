import AdS5CFT4.Localization.WilsonIntegratedStrongKernel
/-! Exact radial primitive of the integrated two-ambient correlator.
After angular integration, put F=log r(1+r²)/(1−r²),
L=log(1+r)−log(1−r), tailPrim=2r log r/(1−r²).
The independent derivative identities F'=radial/r,
L'=2/(1−r²), tailPrim'=(1+F)L' prove that
P=(1+F)L−tailPrim differentiates to the actual radial readout.
No asserted value of the improper integral. -/
noncomputable section
open Real Set
namespace AdS5CFT4.Localization.WilsonIntegratedStrong

def F(r:ℝ):ℝ:=log r*(1+r^2)/(1-r^2)
def tailPrim(r:ℝ):ℝ:=2*r*log r/(1-r^2)
def prim(r:ℝ):ℝ:=(1+F r)*angleLog r-tailPrim r
def radialRead(r:ℝ):ℝ:=radial r/r*angleLog r
lemma omSq_pos{r:ℝ}(R:r∈Ioo (0:ℝ) 1):0<1-r^2:=by
  have tailPrim:=mul_pos (sub_pos.mpr R.2) (show 0<1+r by linarith [R.1])
  nlinarith
lemma angle_jet{r:ℝ}(R:r∈Ioo (0:ℝ) 1):HasDerivAt angleLog (2/(1-r^2)) r:=by
  have A:1+r≠0:=by linarith [R.1]
  have B:1-r≠0:=sub_ne_zero.mpr R.2.ne'
  have U:=((hasDerivAt_id r).const_add 1).log A
  have V:=((hasDerivAt_id r).const_sub 1).log B
  convert U.sub V using 1
  · rfl
  · simp only [id_eq]
    field_simp [A,B,(omSq_pos R).ne']
    <;>ring
lemma F_jet{r:ℝ}(R:r∈Ioo (0:ℝ) 1):HasDerivAt F (radial r/r) r:=by
  have H:=((hasDerivAt_log R.1.ne').mul ((hasDerivAt_pow 2 r).const_add 1)).div
    ((hasDerivAt_pow 2 r).const_sub 1) (omSq_pos R).ne'
  convert H using 1
  · rfl
  · simp only [radial,numerator,Pi.mul_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp [R.1.ne',(omSq_pos R).ne']
    <;>ring
lemma T_jet{r:ℝ}(R:r∈Ioo (0:ℝ) 1):HasDerivAt tailPrim ((1+F r)*(2/(1-r^2))) r:=by
  have H:=(((hasDerivAt_id r).const_mul (2:ℝ)).mul (hasDerivAt_log R.1.ne')).div
    ((hasDerivAt_pow 2 r).const_sub 1) (omSq_pos R).ne'
  convert H using 1
  · rfl
  · simp only [F,Pi.mul_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp [R.1.ne',(omSq_pos R).ne']
    <;>ring
theorem prim_jet{r:ℝ}(R:r∈Ioo (0:ℝ) 1):HasDerivAt prim (radialRead r) r:=by
  have H:=(((F_jet R).const_add 1).mul (angle_jet R)).sub (T_jet R)
  convert H using 1 <;> first | rfl | (unfold radialRead;ring)
#print axioms prim_jet
end AdS5CFT4.Localization.WilsonIntegratedStrong
