import AdS5CFT4.Protected.ExtremalMovingSource

/-! # The real normal derivative current on a fixed cutoff surface
The normal is chosen toward increasing z. Reversing it reverses the final
answer. These are the actual radial derivatives of three unnormalized KG
solutions at exactly Δ₃=Δ₁+Δ₂, not continuations in the spherical charges.
The split exhibits the surviving m+1 Poisson profile and two vanishing
short-leg contributions. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Witten Witten.Contact
def bulk (k z:ℝ) (X a:E4):ℝ:=genK 1 k z (dist X a^2)
def normal (k z:ℝ) (X a:E4):ℝ:=z*deriv (fun u=>bulk k u X a) z
def slice (m z:ℝ) (X w:E4):ℝ:=z^(m-4)*bulk m z X w
def current (q r z:ℝ) (x y w X:E4):ℝ:=
 (z^4)⁻¹*(bulk (q+r) z X w*(z*deriv (fun t=>bulk r t X x*bulk q t X y) z)-
  (bulk r z X x*bulk q z X y)*normal (q+r) z X w)
lemma bulk_as_raw (k:ℝ) {z:ℝ} (hz:0<z) (X a:E4):bulk k z X a=scalarBulkKernel k z X a:=by
 unfold bulk genK scalarBulkKernel
 rw [div_rpow hz.le (by positivity),rpow_neg (by positivity)];ring
lemma bulk_deriv (k:ℝ) {z:ℝ} (hz:0<z) (X a:E4):
 HasDerivAt (fun u=>bulk k u X a) (bulk k z X a*(k/z-2*k*z/(dist X a^2+z^2))) z:=
 gen_height 1 hz (by positivity)
lemma normal_form (k:ℝ) {z:ℝ} (hz:0<z) (X a:E4):
 normal k z X a=bulk k z X a*(k-2*k*frac z X a):=by
 rw [normal,(bulk_deriv k hz X a).deriv,frac]
 field_simp [hz.ne',(show 0<dist X a^2+z^2 by positivity).ne'] <;> ring
lemma slice_is_peak {m:ℝ} (hm:2<m) {z:ℝ} (hz:0<z) (X w:E4):
 slice m z X w=kernelMass 4 m*boundaryPeak m z w X:=by
 rw [slice,bulk_as_raw _ hz,boundaryPeak]
 simp only [scalarBulkKernel,dist_comm w X]
 field_simp [(kernelMass_pos hm).ne']
lemma slide (m:ℝ) {z:ℝ} (hz:0<z) (X w:E4):slice m z X w*frac z X w=slice (m+1) z X w:=by
 have D:0<dist X w^2+z^2:=by positivity
 unfold slice bulk genK frac
 rw [show m+1-4=(m-4)+1 by ring,rpow_add hz,rpow_one,rpow_add hz,rpow_one,
   show -(m+1)=-m+(-1) by ring,rpow_add D,rpow_neg_one]
 ring
lemma shell_three (q r:ℝ) {z:ℝ} (hz:0<z) (x y w X:E4):
 (z^4)⁻¹*(bulk r z X x*bulk q z X y*bulk (q+r) z X w)=
 short r z X x*short q z X y*slice (q+r) z X w:=by
 have E:z^(q+r-4)=z^q*z^r*(z^4)⁻¹:=by
   rw [rpow_sub hz,rpow_add hz];norm_num;ring
 unfold slice;rw [E];unfold bulk genK short;ring
theorem splits (q r:ℝ) {z:ℝ} (hz:0<z) (x y w X:E4):
 current q r z x y w X=
 2*(q+r)*short r z X x*short q z X y*slice (q+r+1) z X w-
 2*r*short r z X x*short q z X y*frac z X x*slice (q+r) z X w-
 2*q*short r z X x*short q z X y*frac z X y*slice (q+r) z X w:=by
 have d (k:ℝ) (a:E4):HasDerivAt (fun t=>bulk k t X a) (deriv (fun t=>bulk k t X a) z) z:=
   (bulk_deriv k hz X a).differentiableAt.hasDerivAt
 have prod:z*deriv (fun t=>bulk r t X x*bulk q t X y) z=
   normal r z X x*bulk q z X y+bulk r z X x*normal q z X y:=by
   change z*deriv ((fun t=>bulk r t X x)*(fun t=>bulk q t X y)) z=_
   rw [((d r x).mul (d q y)).deriv];unfold normal;ring
 rw [current,prod,normal_form _ hz,normal_form _ hz,normal_form _ hz]
 calc
  _=(z^4)⁻¹*(bulk r z X x*bulk q z X y*bulk (q+r) z X w)*
     (2*(q+r)*frac z X w-2*r*frac z X x-2*q*frac z X y):=by ring
  _=_:=by rw [shell_three _ _ hz,←slide (q+r) hz];ring
lemma basic (q r:ℝ) {z:ℝ} (hz:0<z) (x y w X:E4):
 current q r z x y w X=(z^4)⁻¹*(bulk r z X x*bulk q z X y*bulk (q+r) z X w)*
 (2*(q+r)*frac z X w-2*r*frac z X x-2*q*frac z X y):=by
 rw [splits _ _ hz,shell_three _ _ hz,←slide (q+r) hz];ring
theorem physical_split {q r z:ℝ} (hm:2<q+r) (hz:0<z) (x y w:E4) (χ:E4→ℝ) (X:E4):
 χ X*current q r z x y w X=
 (2*(q+r)*kernelMass 4 (q+r+1))*(boundaryPeak (q+r+1) z w X*test q r x y χ z X)-
 (2*r*kernelMass 4 (q+r))*(boundaryPeak (q+r) z w X*(test q r x y χ z X*frac z X x))-
 (2*q*kernelMass 4 (q+r))*(boundaryPeak (q+r) z w X*(test q r x y χ z X*frac z X y)):=by
 rw [splits _ _ hz,slice_is_peak (by linarith:2<q+r+1) hz,slice_is_peak hm hz]
 unfold test;ring
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.physical_split
