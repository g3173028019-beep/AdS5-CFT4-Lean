import AdS5CFT4.Protected.TwoFormSourceInversion
/-! Actual exterior derivative of the two-form bulk-to-boundary
inversion pullback. The second derivatives of the genuine inversion
Jacobian are computed, and their symmetry cancels all Hessian pieces
in the three cyclic coordinate derivatives. The remaining pulled-back
three-form is obtained before the first-order Hodge equation. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real VectorExchange MaxwellSource ProcaSource
def jac(x:V)(i a:Five):ℝ:=ProcaSource.reflect x i a/Q x 0
def jacJet(x:V)(i a m:Five):ℝ:=
 -2*(del i a*x m+del i m*x a+del a m*x i)/(Q x 0)^2+
 8*x i*x a*x m/(Q x 0)^3
lemma jac_read(x:V)(i a:Five):jac x i a=del i a/Q x 0-2*x i*x a/(Q x 0)^2:=by
 unfold jac ProcaSource.reflect
 rw [sub_div]
 simp [div_eq_mul_inv,inv_pow,pow_two,mul_assoc]
lemma jacD{x:V}(hz:0<x 0)(i a m:Five):
 HasDerivAt (fun t=>jac (seg x m t) i a) (jacJet x i a m) 0:=by
 have h:=qpos hz (a:=0) rfl
 have q:=qD x 0 m
 have q2:=q.pow 2
 have A0:=(hasDerivAt_const (0:ℝ) (del i a)).div q (by simpa only [seg0] using h.ne')
 have A1:=(((pD x m i).const_mul 2).mul (pD x m a)).div q2 (by change (Q (seg x m 0) 0)^2≠0;simpa only [seg0] using pow_ne_zero 2 h.ne')
 have D:=A0.sub A1
 simp_rw [jac_read]
 convert D using 1
 simp only [jacJet,Pi.pow_apply,Pi.mul_apply,seg0,Pi.zero_apply,sub_zero,del_symm m i,del_symm m a]
 field_simp [h.ne'] <;>ring
lemma symmetric_jets(x:V)(i a m:Five):jacJet x i a m=jacJet x i m a:=by
 unfold jacJet
 rw [del_symm a m]
 ring
def minor2(x:V)(i j a b:Five):ℝ:=jac x i a*jac x j b-jac x j a*jac x i b
def minor2Jet(x:V)(i j a b m:Five):ℝ:=
 jacJet x i a m*jac x j b+jac x i a*jacJet x j b m-
 (jacJet x j a m*jac x i b+jac x j a*jacJet x i b m)
lemma minor2D{x:V}(hz:0<x 0)(i j a b m:Five):
 HasDerivAt (fun t=>minor2 (seg x m t) i j a b) (minor2Jet x i j a b m) 0:=by
 have A:=((jacD hz i a m).mul (jacD hz j b m)).sub ((jacD hz j a m).mul (jacD hz i b m))
 convert A using 1
 · funext t;rfl
 · simp only [minor2Jet,seg0]
def pulled(n:ℕ)(C:ℝ)(i j:Five)(x:V)(a b:Five):ℝ:=C*ProcaSource.scale n x 0*minor2 x i j a b
lemma pulled_original(n:ℕ)(C:ℝ){x:V}(hz:0<x 0)(i j a b:Five):
 pulled n C i j x a b=lower n C 0 i j x a b:=by
 unfold pulled ProcaSource.scale minor2 jac
 rw [←actual_source n hz C i j a b]
 simp only [dir,(inverseD hz i a).deriv,(inverseD hz j b).deriv,(inverseD hz j a).deriv,(inverseD hz i b).deriv]
 rfl
lemma pulledD(n:ℕ)(C:ℝ){x:V}(hz:0<x 0)(i j a b m:Five):
 HasDerivAt (fun t=>pulled n C i j (seg x m t) a b)
 (C*ProcaSource.scale n x 0*(ProcaSource.logarithmic n x 0 m*minor2 x i j a b+minor2Jet x i j a b m)) 0:=by
 have A:=((scaleD n hz (a:=0) rfl m).const_mul C).mul (minor2D hz i j a b m)
 convert A using 1
 · funext t;rfl
 · simp only [seg0];ring
lemma log_jac(n:ℕ){x:V}(hz:0<x 0)(m:Five):
 ProcaSource.logarithmic n x 0 m=(n:ℝ)*jac x 0 m/(inverse x 0):=by
 unfold ProcaSource.logarithmic inverse jac ProcaSource.reflect
 simp only [Pi.zero_apply,sub_zero,del_symm 0 m]
 field_simp [hz.ne',(qpos hz (a:=0) rfl).ne'] <;>ring
def minor3(x:V)(i j a b c:Five):ℝ:=
 jac x 0 a*minor2 x i j b c-jac x 0 b*minor2 x i j a c+jac x 0 c*minor2 x i j a b
def curl3(n:ℕ)(C:ℝ)(i j:Five)(x:V)(a b c:Five):ℝ:=
 dir (fun y=>pulled n C i j y b c) x a-dir (fun y=>pulled n C i j y a c) x b+
 dir (fun y=>pulled n C i j y a b) x c
lemma cancel_jets(x:V)(i j a b c:Five):
 minor2Jet x i j b c a-minor2Jet x i j a c b+minor2Jet x i j a b c=0:=by
 unfold minor2Jet
 rw [symmetric_jets x i b a,symmetric_jets x j b a,symmetric_jets x i c a,symmetric_jets x j c a,
   symmetric_jets x i c b,symmetric_jets x j c b]
 ring
theorem actual_curl(n:ℕ)(C:ℝ){x:V}(hz:0<x 0)(i j a b c:Five):
 curl3 n C i j x a b c=C*(n:ℝ)*ProcaSource.scale n x 0/(inverse x 0)*minor3 x i j a b c:=by
 unfold curl3 dir
 rw [(pulledD n C hz i j b c a).deriv,(pulledD n C hz i j a c b).deriv,(pulledD n C hz i j a b c).deriv]
 simp_rw [log_jac n hz]
 unfold minor3
 linear_combination C*ProcaSource.scale n x 0*cancel_jets x i j a b c
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.symmetric_jets
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.actual_curl
