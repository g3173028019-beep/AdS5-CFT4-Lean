import AdS5CFT4.Gauge.BosonStarLeading
/-! Actual amplitude-squared jets of the exact original Einstein system.
The scalar stress starts at s=ε²; the two independent leading real
scalars share the canonical polar radius ε f. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real Filter
open scoped Topology

def Fm(r s:ℝ):ℝ:=F0 r+s*f2 r
def Fm1(r s:ℝ):ℝ:=2*r+s*(-m21 r/r^2+2*m2 r/r^3)
def Fm2(r s:ℝ):ℝ:=2+s*(-m22 r/r^2+4*m21 r/r^3-6*m2 r/r^4)
def dM(r s:ℝ):ℝ:=s*d2 r
def dM1(r s:ℝ):ℝ:=s*d21 r
def dM2(r s:ℝ):ℝ:=s*d22 r

theorem original_lapse_radial_first {r:ℝ}(rp:0<r)(s:ℝ):
    HasDerivAt (fun r=>Fm r s) (Fm1 r s) r:=by
  have M:= (mass_jet r).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ rp.ne')
  have P:HasDerivAt f2 (-m21 r/r^2+2*m2 r/r^3) r:=by
    have E:f2=ᶠ[𝓝 r](fun x=> -(m2 x/x^2)):=(eventually_gt_nhds rp).mono fun x xp=>by simpa [neg_div] using true_mass_lapse xp
    apply (M.neg.congr_of_eventuallyEq E).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [rp.ne'] <;>ring
  convert (F0_jet r).add (P.const_mul s) using 1
  · rfl
  · unfold Fm1;ring

theorem actual_temp_jet(r:ℝ):
    HasDerivAt (fun s=>temp (Fm r s) (Fm1 r s) (Fm2 r s) (dM1 r s) (dM2 r s) r) (t2 r) 0:=by
  have X:=hasDerivAt_id' (0:ℝ)
  have f:HasDerivAt (Fm r) (f2 r) 0:=by convert (X.mul_const (f2 r)).const_add (F0 r) using 1 <;>first | rfl | ring
  have f1:HasDerivAt (Fm1 r) (-m21 r/r^2+2*m2 r/r^3) 0:=by convert (X.mul_const _).const_add (2*r) using 1 <;>first | rfl | ring
  have f2':HasDerivAt (Fm2 r) (-m22 r/r^2+4*m21 r/r^3-6*m2 r/r^4) 0:=by convert (X.mul_const _).const_add 2 using 1 <;>first | rfl | ring
  have d1:HasDerivAt (dM1 r) (d21 r) 0 :=by convert X.mul_const _ using 1 <;>first | rfl | ring
  have d2':HasDerivAt (dM2 r) (d22 r) 0 :=by convert X.mul_const _ using 1 <;>first | rfl | ring
  have J:=(((((f.mul (d1.pow 2)).neg.add (((f.mul d1).const_mul 3).div_const r)).add
      (f.mul d2')).add (((f1.mul d1).const_mul 3).div_const 2)).sub
      ((f1.const_mul 3).div_const (2*r))).sub (f2'.div_const 2)
  convert J using 1
  · funext s;unfold temp;simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply];ring
  · simp [t2,Fm,Fm1,Fm2,dM1,dM2,Pi.pow_apply,Pi.mul_apply];ring

#print axioms original_lapse_radial_first
#print axioms actual_temp_jet
end AdS5CFT4.Gauge.BosonStar
