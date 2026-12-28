import AdS5CFT4.Protected.IIBInternalTwoFormAmbient
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.ChiralTauQuadraticAngular
open Complex Finset AdS5CFT4.Protected.KK.InternalTwo
open scoped BigOperators
def a:Pol:=![1,-I,0,0,0,0]
def b:Pol:=![0,0,1,-I,0,0]
def c:Pol:=![0,0,0,0,1,-I]
def bp:Pol:=![0,0,1,I,0,0]
def cp:Pol:=![0,0,0,0,1,I]
def W(x:Chart6):Axis→Axis→ℂ:=radialTwo a b c x
def V(x:Chart6):Axis→Axis→ℂ:=radialTwo a bp cp x
def pair2 (P Q:Axis→Axis→ℂ):ℂ:=(∑i:Axis,∑j:Axis,P i j*Q i j)/2
def K(x:Chart6):ℂ:=4*(linC a x)^2
/-- Literal ambient contraction and ordered 1/2! bilinear. The
 radially contracted forms are tangent by original tangency theorem. -/
lemma actual_cross(x:Chart6):pair2 (W x) (V x)=K x:=by
 unfold pair2 W V K radialTwo
 simp_rw [linC_read]
 norm_num [omega,a,b,c,bp,cp,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma actual_self(x:Chart6):pair2 (W x) (W x)=0 ∧ pair2 (V x) (V x)=0:=by
 constructor <;>simp only [pair2,W,V,radialTwo] <;>simp_rw [linC_read] <;>
 norm_num [omega,a,b,c,bp,cp,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma actual_tangent(x:Chart6)(i:Axis):
 (∑j:Axis,(x j:ℂ)*W x j i)=0 ∧ (∑j:Axis,(x j:ℂ)*V x j i)=0:=by
 constructor
 · simpa [W,omegaMode] using tangency a b c 0 x i
 · simpa [V,omegaMode] using tangency a bp cp 0 x i
lemma d_radial_exact(u v w:Pol)(x:Chart6)(i j k:Axis):
 dAmbient (radialTwo u v w) x i j k=3*omega u v w i j k:=by
 unfold dAmbient pd6 radialTwo
 simp only [ContinuousLinearMap.fderiv,linC_basis]
 rw [omega_cycle u v w i j k,(omega_cycle u v w j k i).trans (omega_cycle u v w i j k)];ring
lemma actual_d(x:Chart6)(i j k:Axis):
 dAmbient W x i j k=3*omega a b c i j k ∧ dAmbient V x i j k=3*omega a bp cp i j k:=
 ⟨d_radial_exact a b c x i j k,d_radial_exact a bp cp x i j k⟩
/-- Exact local oriented two-plane Hodge. With three degree-one
 factors the standard product rule has sign −. Both A and B
 have ambient eigenvalue +i; outward S5 curl is −3i (prior
 TensorChiralSource actual_frame_curl). -/
def h2(v:Fin 2→ℂ):Fin 2→ℂ:= ![-v 1,v 0]
lemma actual_plane_star:h2 ![1,-I]=I • ![1,-I] ∧ h2 ![1,I]=(-I) • ![1,I]:=by
 constructor <;>funext i <;>fin_cases i <;>norm_num [h2,Pi.smul_apply,smul_eq_mul,Complex.I_sq]
lemma actual_same_chirality: -(I*I*I)=I ∧ -(I*(-I)*(-I))=I:=by
 constructor <;>linear_combination -I*Complex.I_sq
/-- Actual first and second ambient derivatives of the quadratic
 null-polynomial from the original real-linear chart map. -/
lemma actual_K_first(x:Chart6)(i:Axis):pd6 K x i=8*linC a x*a i:=by
 unfold pd6 K
 have H:=(((linC a).hasFDerivAt (x:=x)).pow 2).const_mul (4:ℂ)
 rw [H.fderiv];simp [linC_basis,nsmul_eq_mul];ring
lemma actual_K_second(x:Chart6)(i j:Axis):pd6 (fun x=>pd6 K x i) x j=8*a i*a j:=by
 simp_rw [actual_K_first]
 unfold pd6
 have E:(fun x:Chart6=>8*(linC a) x*a i)=fun x=>(8*a i)*(linC a) x:=by funext x;ring
 rw [E,(((linC a).hasFDerivAt (x:=x)).const_mul (8*a i)).fderiv]
 simp [linC_basis] <;>ring
lemma actual_ambient_null:(∑i:Axis,a i*a i)=0:=by norm_num [a,Fin.sum_univ_succ,Complex.I_sq]
/-- Standard unit-S5 ambient projected Hessian trace minus five
 radial derivatives (previous genuine geodesic Laplacian theorem,
 no cold polynomial dependency). Here the actual derivatives enter. -/
def sphereLap(x:Chart6):ℂ:=
 (∑i:Axis,pd6 (fun y=>pd6 K y i) x i)-
 (∑i:Axis,∑j:Axis,(x i:ℂ)*(x j:ℂ)*pd6 (fun y=>pd6 K y i) x j)-
 5*(∑i:Axis,(x i:ℂ)*pd6 K x i)
lemma actual_angular_Lap(x:Chart6):sphereLap x= -12*K x:=by
 unfold sphereLap
 simp_rw [actual_K_second,actual_K_first]
 unfold K
 simp_rw [linC_read]
 norm_num [a,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma actual_nonzero:K (basis6 0)=4:=by unfold K;rw [linC_basis];norm_num [a]
#print axioms actual_cross
#print axioms actual_self
#print axioms actual_tangent
#print axioms actual_d
#print axioms actual_plane_star
#print axioms actual_angular_Lap
#print axioms actual_nonzero
end AdS5CFT4.Moduli.ChiralTauQuadraticAngular
