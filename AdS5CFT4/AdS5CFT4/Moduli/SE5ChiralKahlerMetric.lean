import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.SE5ChiralKahlerMetric
open Complex Filter Real
open scoped Topology
def nrm(z:ℂ):ℝ:=z.re^2+z.im^2
def height(W Z:ℂ):ℝ:=W.im-nrm Z
def slope(dW Z dZ:ℂ):ℝ:=dW.im-2*(Z.re*dZ.re+Z.im*dZ.im)
def hPath(W Z dW dZ:ℂ)(t:ℝ):ℝ:=height (W+(t:ℂ)*dW) (Z+(t:ℂ)*dZ)
lemma actual_height_path(W Z dW dZ:ℂ)(t:ℝ):hPath W Z dW dZ t=height W Z+t*slope dW Z dZ-t^2*nrm dZ:=by
 unfold hPath height slope nrm
 simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;>ring
lemma actual_height_jet(W Z dW dZ:ℂ)(t:ℝ):HasDerivAt (hPath W Z dW dZ) (slope dW Z dZ-2*t*nrm dZ) t:=by
 have E:hPath W Z dW dZ=(fun t:ℝ=>height W Z+t*slope dW Z dZ-t^2*nrm dZ):=funext fun t=>actual_height_path W Z dW dZ t
 rw [E]
 apply (((((hasDerivAt_id' t).mul_const (slope dW Z dZ)).const_add (height W Z)).sub ((hasDerivAt_pow 2 t).mul_const (nrm dZ)))).congr_deriv
 ring
def KPath(W Z dW dZ:ℂ)(t:ℝ):ℝ:= -Real.log (hPath W Z dW dZ t)
def Kprime(W Z dW dZ:ℂ)(t:ℝ):ℝ:=(-slope dW Z dZ+t*(2*nrm dZ))/hPath W Z dW dZ t
lemma actual_Kprime(W Z dW dZ:ℂ)(t:ℝ)(hp:0<hPath W Z dW dZ t):
 HasDerivAt (KPath W Z dW dZ) (Kprime W Z dW dZ t) t:=by
 apply (((actual_height_jet W Z dW dZ t).log hp.ne').neg).congr_deriv
 unfold Kprime;ring
def hess(W Z dW dZ:ℂ):ℝ:=2*nrm dZ/height W Z+(slope dW Z dZ)^2/(height W Z)^2
/-- Actual second derivative of −log h in an affine complex direction;
 not a formal metric assigned in advance. -/
theorem actual_Khessian(W Z dW dZ:ℂ)(hp:0<height W Z):HasDerivAt (fun t=>deriv (KPath W Z dW dZ) t) (hess W Z dW dZ) 0:=by
 have H0:hPath W Z dW dZ 0=height W Z:=by rw [actual_height_path];ring
 have B:HasDerivAt (Kprime W Z dW dZ) (hess W Z dW dZ) 0:=by
  have D:=(((hasDerivAt_id' (0:ℝ)).mul_const (2*nrm dZ)).const_add (-slope dW Z dZ)).div (actual_height_jet W Z dW dZ 0) (by rw [H0];exact hp.ne')
  apply D.congr_deriv
  unfold hess;rw [H0];simp;field_simp [hp.ne'] <;> ring
 have pos:∀ᶠ t:ℝ in 𝓝 0,0<hPath W Z dW dZ t:=(actual_height_jet W Z dW dZ 0).continuousAt.eventually (eventually_gt_nhds (by rw [H0];exact hp))
 apply B.congr_of_eventuallyEq
 filter_upwards [pos] with t ht
 exact (actual_Kprime W Z dW dZ t ht).deriv
/-- ∂∂bar of K: complex directional Levi metric is the 1/4 sum
 of the two true real affine Hessians. -/
def kahler(W Z dW dZ:ℂ):ℝ:=(hess W Z dW dZ+hess W Z (I*dW) (I*dZ))/4
lemma actual_hermitian(W Z dW dZ:ℂ)(hp:0<height W Z):
 kahler W Z dW dZ=nrm dZ/height W Z+nrm ((-I/2)*dW-star Z*dZ)/(height W Z)^2:=by
 unfold kahler hess slope nrm
 simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;>norm_num <;>field_simp [hp.ne'] <;>ring
-- Physical Siegel point W=−a+i e^(−Φ), Z=2ρ e^(−Φ/2)e^(iθ).
def Wcoord(a phi:ℝ):ℂ:=⟨-a,Real.exp (-phi)⟩
def Zcoord(r phi theta:ℝ):ℂ:=⟨2*r*Real.exp (-phi/2)*Real.cos theta,2*r*Real.exp (-phi/2)*Real.sin theta⟩
def Wscaled(a E:ℝ):ℂ:=⟨-a,E^2⟩
def Zscaled(r E:ℝ):ℂ:=⟨2*r*E,0⟩
def dWscaled(E b c:ℝ):ℂ:=⟨-E^2*b,-E^2*c⟩
def dZscaled(E r u P c:ℝ):ℂ:=⟨E*(2*u-r*c),2*r*E*P⟩
lemma actual_W_point(a phi:ℝ):Wcoord a phi=Wscaled a (Real.exp (-phi/2)):=by
 apply Complex.ext
 · rfl
 · change Real.exp (-phi)=Real.exp (-phi/2)^2; rw [pow_two,←Real.exp_add]; congr 1 <;>ring
lemma actual_Z_point(r phi:ℝ):Zcoord r phi 0=Zscaled r (Real.exp (-phi/2)):=by apply Complex.ext <;>simp [Zcoord,Zscaled]
/-- Actual original axion-dilaton chart directional derivatives;
 da=e^(−Φ)b, dΦ=c. -/
lemma actual_W_jet(a phi b c:ℝ):HasDerivAt (fun t=>(Wcoord (a+t*Real.exp (-phi)*b) (phi+t*c)).re) (-Real.exp (-phi)*b) 0 ∧
 HasDerivAt (fun t=>(Wcoord (a+t*Real.exp (-phi)*b) (phi+t*c)).im) (-Real.exp (-phi)*c) 0:=by
 constructor
 · change HasDerivAt (fun t:ℝ=> -(a+t*Real.exp (-phi)*b)) (-Real.exp (-phi)*b) 0
   convert ((((hasDerivAt_id' (0:ℝ)).mul_const (Real.exp (-phi))).mul_const b).const_add a).neg using 1 <;> simp <;> ring
 · apply ((((hasDerivAt_id' (0:ℝ)).mul_const c).const_add phi).neg.exp).congr_deriv
   norm_num <;>ring
lemma actual_Z_jet(r phi u P c:ℝ):HasDerivAt (fun t=>(Zcoord (r+t*u) (phi+t*c) (t*P)).re) (Real.exp (-phi/2)*(2*u-r*c)) 0 ∧
 HasDerivAt (fun t=>(Zcoord (r+t*u) (phi+t*c) (t*P)).im) (2*r*Real.exp (-phi/2)*P) 0:=by
 have R:=((hasDerivAt_id' (0:ℝ)).mul_const u).const_add r
 have E:=((((hasDerivAt_id' (0:ℝ)).mul_const c).const_add phi).neg.div_const 2).exp
 have Pjet: HasDerivAt (fun t:ℝ=>t*P) P 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const P
 constructor
 · apply (((R.const_mul 2).mul E).mul Pjet.cos).congr_deriv
   norm_num <;>ring
 · apply (((R.const_mul 2).mul E).mul Pjet.sin).congr_deriv
   norm_num <;>ring
-- The same s,Q as the actual independent 5d normal equations.
def s (r:ℝ):ℝ:=1-4*r^2
def Q(P b:ℝ):ℝ:=P-b/2
lemma actual_scaled_height(a r E:ℝ):height (Wscaled a E) (Zscaled r E)=E^2*s r:=by unfold height Wscaled Zscaled nrm s;norm_num <;>ring
/-- Actual Kähler target metric in physical real variables. The
 Einstein-normalized source sigma kinetic is exactly −2 times
 this metric (the phase direction P may be gauge covariant). -/
theorem actual_Kahler_read(a r E u P b c:ℝ)(he:0<E)(hs:0<s r):
 kahler (Wscaled a E) (Zscaled r E) (dWscaled E b c) (dZscaled E r u P c)=4/(s r)^2*(u^2+r^2*(Q P b)^2)+(b^2+c^2)/(4*s r):=by
 rw [actual_hermitian _ _ _ _ (by rw [actual_scaled_height];positivity),actual_scaled_height]
 unfold nrm Zscaled dWscaled dZscaled Q
 simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im] <;>norm_num <;>field_simp [hs.ne',he.ne'] <;>unfold s <;>ring
#print axioms actual_Khessian
#print axioms actual_hermitian
#print axioms actual_W_point
#print axioms actual_Z_point
#print axioms actual_W_jet
#print axioms actual_Z_jet
#print axioms actual_Kahler_read
end AdS5CFT4.Moduli.SE5ChiralKahlerMetric
