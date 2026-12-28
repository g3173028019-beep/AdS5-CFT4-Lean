import AdS5CFT4.Protected.ChargedBFBosonAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Protected.AlignedBPSParticle
open Real Finset Matrix
open AdS5CFT4.Protected.ChargedBFStar
abbrev I:=Fin 6
def Y(t:ℝ):I→ℝ:=![cos t,sin t,0,0,0,0]
def V(t:ℝ):I→ℝ:=![-sin t,cos t,0,0,0,0]
def weights(X:ℝ):I→ℝ:=![exp X,exp X,exp (-X/2),exp (-X/2),exp (-X/2),exp (-X/2)]
theorem actual_Y_tangent(t:ℝ)(i:I):HasDerivAt (fun x=>Y x i) (V t i) t:=by
 fin_cases i <;> first | simpa [Y,V] using hasDerivAt_cos t | simpa [Y,V] using hasDerivAt_sin t | simpa [Y,V] using hasDerivAt_const t (0:ℝ)
lemma actual_T(X:ℝ):T X 0=diagonal (weights X):=by unfold T diagT A B S scaleC weights v;simp
def Delta(X t:ℝ):ℝ:=∑i:I,weights X i*(Y t i)^2
def rawAngle(X t:ℝ):ℝ:=∑i:I,(weights X i)⁻¹*(V t i)^2
theorem actual_plane_read(X t:ℝ):Delta X t=exp X∧rawAngle X t=exp (-X):=by
 constructor
 · norm_num [Delta,weights,Y,Fin.sum_univ_six];linear_combination exp X*(sin_sq_add_cos_sq t)
 · norm_num [rawAngle,weights,V,Fin.sum_univ_six,Real.exp_neg];linear_combination (exp X)⁻¹*(sin_sq_add_cos_sq t)
-- Actual selected uplift external frame and single cyclic angle.
def ext(X t:ℝ):ℝ:=sqrt (Delta X t)
def fiber(X t:ℝ):ℝ:=rawAngle X t/ext X t
theorem warp_read(X t:ℝ):ext X t=exp (X/2)∧fiber X t=exp (-3*X/2):=by
 rcases actual_plane_read X t with ⟨A,B⟩
 have H:ext X t=exp (X/2):=by unfold ext;rw [A,←Real.exp_half]
 refine ⟨H,?_⟩
 unfold fiber;rw [B,H,←Real.exp_sub];congr 1;ring
def shell(X t p2 q:ℝ):ℝ:=p2/ext X t+q^2/fiber X t
def mass(X q:ℝ):ℝ:=q*exp X
theorem actual_null_mass(X t p2 q:ℝ):shell X t p2 q=0↔p2=-(mass X q)^2:=by
 rcases warp_read X t with ⟨A,B⟩
 have E:exp (X/2)/exp (-3*X/2)=(exp X)^2:=by rw [←Real.exp_sub,pow_two,←Real.exp_add];congr 1;ring
 have F:shell X t p2 q*exp (X/2)=p2+(mass X q)^2:=by
   unfold shell mass; rw [A,B,mul_pow,add_mul]
   rw [div_mul_cancel₀ _ (Real.exp_ne_zero _)]
   rw [show q^2/exp (-3*X/2)*exp (X/2)=q^2*(exp (X/2)/exp (-3*X/2)) by ring,E]
 constructor
 · intro H;rw [H,zero_mul] at F;linarith
 · intro H;rw [H,neg_add_cancel] at F;rw [H]
   exact (mul_eq_zero.mp F).resolve_right (Real.exp_ne_zero _)
def scalarRate(κ:ℝ):ℝ:=2*κ/sqrt 3
lemma scalarRate_sq(κ:ℝ):(scalarRate κ)^2=4*κ^2/3:=by unfold scalarRate;rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(3:ℝ))];ring
theorem canonical_scalar_kinetic{κ:ℝ}(hκ:0<κ)(X dx:ℝ):
 (1/(2*κ^2))*AdS5CFT4.Gauge.SO6.scalarDensity (T X 0) (P (A X 0) (B X 0) (scaleC X) (scalarRate κ*dx) (0/S 0) 0)= -dx^2/2:=by
 rw [true_kinetic X 0 (scalarRate κ*dx) 0 0]
 norm_num;rw [mul_pow,scalarRate_sq];field_simp [hκ.ne'] <;>ring
def canonicalMass(κ q z:ℝ):ℝ:=mass (scalarRate κ*z) q
def sourceCharge(κ q:ℝ):ℝ:=2*κ*q/sqrt 3
theorem scalar_source(κ q:ℝ):HasDerivAt (canonicalMass κ q) (sourceCharge κ q) 0:=by
 have D:=(((hasDerivAt_id' (0:ℝ)).const_mul (scalarRate κ)).exp.const_mul q)
 convert D using 1
 · rfl
 · unfold sourceCharge scalarRate;norm_num;ring
def potential(X:ℝ):ℝ:= -8*exp (X/2)-4*exp (-X)
lemma true_pot(X:ℝ):AdS5CFT4.Gauge.SO6.potential 1 (T X 0)=potential X:=by rw [true_potential];unfold pot S potential;norm_num
def cpV(κ z:ℝ):ℝ:=(1/(2*κ^2))*potential (scalarRate κ*z)
def cpVprime(κ z:ℝ):ℝ:=(1/(2*κ^2))*(-4*exp (scalarRate κ*z/2)+4*exp (-scalarRate κ*z))*scalarRate κ
lemma cpV_jet(κ z:ℝ):HasDerivAt (cpV κ) (cpVprime κ z) z:=by
 have D:HasDerivAt (fun x=>scalarRate κ*x) (scalarRate κ) z:=by simpa using (hasDerivAt_id' z).const_mul (scalarRate κ)
 have H:=((((D.div_const 2).exp.const_mul (-8)).sub (D.neg.exp.const_mul 4)).const_mul (1/(2*κ^2)))
 convert H using 1
 · funext x;unfold cpV potential;simp only [Pi.sub_apply,Pi.neg_apply] <;>ring
 · unfold cpVprime;simp only [Pi.neg_apply];ring
theorem canonical_BF_mass{κ:ℝ}(hκ:0<κ):deriv (deriv (cpV κ)) 0= -4:=by
 have E:deriv (cpV κ)=cpVprime κ:=funext (fun z=>(cpV_jet κ z).deriv)
 rw [E]
 have D:HasDerivAt (fun x=>scalarRate κ*x) (scalarRate κ) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (scalarRate κ)
 have H:=((((D.div_const 2).exp.const_mul (-4)).add (D.neg.exp.const_mul 4)).const_mul (1/(2*κ^2))).mul_const (scalarRate κ)
 have J:HasDerivAt (cpVprime κ) (-4) 0:=by
  convert H using 1
  · funext x;unfold cpVprime;simp only [Pi.add_apply,Pi.neg_apply] <;>ring
  · norm_num;have F:=scalarRate_sq κ;field_simp [hκ.ne'];nlinarith only [F]
 exact J.deriv
#print axioms actual_plane_read
#print axioms actual_null_mass
#print axioms canonical_scalar_kinetic
#print axioms scalar_source
#print axioms canonical_BF_mass
end AdS5CFT4.Protected.AlignedBPSParticle
