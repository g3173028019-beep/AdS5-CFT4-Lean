import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.GaugeMixedPrincipal
open Finset
open scoped BigOperators
variable {H V I:Type*}[Fintype H][Fintype V][Fintype I]
def gram(h:I→I→ℝ)(x y:I→ℝ):ℝ:=∑i,∑j,h i j*x i*y j
lemma gram_scaleL(h:I→I→ℝ)(x y:I→ℝ)(t:ℝ):gram h (fun i=>t*x i) y=t*gram h x y:=by
  unfold gram;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;ring
lemma gram_scaleR(h:I→I→ℝ)(x y:I→ℝ)(t:ℝ):gram h x (fun i=>t*y i)=t*gram h x y:=by
  unfold gram;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;ring
/-- Original DY horizontal lift at fixed angular point, along A(s,t)=stB. g,h absorb actual warp; E is a tangent chart basis. -/
def pull(g:H→H→ℝ)(h:I→I→ℝ)(B:H→I→ℝ)(E:V→I→ℝ)(s t:ℝ):H⊕V→H⊕V→ℝ
 | .inl a,.inl b=>g a b+gram h (fun i=>s*t*B a i) (fun i=>s*t*B b i)
 | .inl a,.inr m=>gram h (fun i=>s*t*B a i) (E m)
 | .inr m,.inl a=>gram h (fun i=>s*t*B a i) (E m)
 | .inr m,.inr n=>gram h (E m) (E n)
lemma actual_cross_first(g:H→H→ℝ)(h:I→I→ℝ)(B:H→I→ℝ)(E:V→I→ℝ)(s:ℝ)(a:H)(m:V):
 HasDerivAt (fun t=>pull g h B E s t (.inl a) (.inr m)) (s*gram h (B a) (E m)) 0:=by
  simp only [pull,gram_scaleL]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul s).mul_const (gram h (B a) (E m)))
lemma actual_cross_hessian(g:H→H→ℝ)(h:I→I→ℝ)(B:H→I→ℝ)(E:V→I→ℝ)(a:H)(m:V):
 HasDerivAt (fun s=>deriv (fun t=>pull g h B E s t (.inl a) (.inr m)) 0) (gram h (B a) (E m)) 0:=by
  simp_rw [(actual_cross_first g h B E _ a m).deriv]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (gram h (B a) (E m)))
lemma actual_horizontal_first(g:H→H→ℝ)(h:I→I→ℝ)(B:H→I→ℝ)(E:V→I→ℝ)(s:ℝ)(a b:H):
 HasDerivAt (fun t=>pull g h B E s t (.inl a) (.inl b)) 0 0:=by
  simp only [pull,gram_scaleL,gram_scaleR]
  have J:=((hasDerivAt_id' (0:ℝ)).const_mul s)
  simpa using (((J.mul (J.mul_const (gram h (B a) (B b)))).const_add (g a b)))
lemma actual_horizontal_hessian(g:H→H→ℝ)(h:I→I→ℝ)(B:H→I→ℝ)(E:V→I→ℝ)(a b:H):
 HasDerivAt (fun s=>deriv (fun t=>pull g h B E s t (.inl a) (.inl b)) 0) 0 0:=by
  simp_rw [(actual_horizontal_first g h B E _ a b).deriv]
  exact hasDerivAt_const _ _
def invBlock(q:H→H→ℝ)(v:V→V→ℝ):H⊕V→H⊕V→ℝ
 | .inl a,.inl b=>q a b
 | .inr a,.inr b=>v a b
 | _,_=>0
/-- Difference of original second metric jets when ∂B=B=0 at the point,
with no change of lower jets. B a b c m = ∂a∂b g_cm.
Only mixed metric and horizontal derivative slots can survive by the
true DY Hessian above. -/
def hess(B:H→H→H→V→ℝ):H⊕V→H⊕V→H⊕V→H⊕V→ℝ
 | .inl a,.inl b,.inl c,.inr m=>B a b c m
 | .inl a,.inl b,.inr m,.inl c=>B a b c m
 | _,_,_,_=>0
def dGamma(q:H→H→ℝ)(v:V→V→ℝ)(B:H→H→H→V→ℝ)(r k i j:H⊕V):ℝ:=
  ∑l,invBlock q v k l*(hess B r i j l+hess B r j i l-hess B r l i j)/2
def dRic(q:H→H→ℝ)(v:V→V→ℝ)(B:H→H→H→V→ℝ)(i j:H⊕V):ℝ:=
  ∑k,(dGamma q v B k k i j-dGamma q v B j k i k)
lemma actual_vertical_der(q:H→H→ℝ)(v:V→V→ℝ)(B:H→H→H→V→ℝ)(m:V)(k i j:H⊕V):
 dGamma q v B (.inr m) k i j=0:=by unfold dGamma;apply sum_eq_zero;intro l _;cases i <;> cases j <;> cases l <;> simp [hess]
lemma actual_horizontal_connection(q:H→H→ℝ)(v:V→V→ℝ)(B:H→H→H→V→ℝ)(a μ:H)(m:V):
 dGamma q v B (.inl a) (.inl a) (.inl μ) (.inr m)=∑b:H,q a b*(B a μ b m-B a b μ m)/2:=by
  unfold dGamma;rw [Fintype.sum_sum_type];simp [invBlock,hess]
/-- Original mixed Ricci second-jet difference: ΓΓ terms cancel because
zero and first metric jets coincide. No orthogonality of exterior q
needed; no scalar or Einstein equation postulated. -/
theorem actual_mixed_Ricci_derivative(q:H→H→ℝ)(v:V→V→ℝ)(B:H→H→H→V→ℝ)(μ:H)(m:V):
 dRic q v B (.inl μ) (.inr m)=∑a:H,∑b:H,q a b*(B a μ b m-B a b μ m)/2:=by
  unfold dRic;rw [Fintype.sum_sum_type];simp [actual_vertical_der,actual_horizontal_connection]
#print axioms actual_cross_hessian
#print axioms actual_horizontal_hessian
#print axioms actual_vertical_der
#print axioms actual_mixed_Ricci_derivative
end AdS5CFT4.Moduli.GaugeMixedPrincipal
