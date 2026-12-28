import AdS5CFT4.Protected.GlobalBubbleScalarPrimaryContact
import AdS5CFT4.Protected.GlobalContactPhysicalWave
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace AdS5CFT4.Protected.GlobalPrimaryScalar
open GlobalContactSpin Complex Finset Real
open scoped ComplexConjugate

def center (u:ℂ):Ambient:=(u,u⁻¹,0)
lemma center_hyper {u:ℂ}(U:u≠0):hyper (center u)=1:=by simp [center,hyper,bil,U]
lemma K_zero (v:Vec)(z:Ambient):Kstep v z 0=z:=by rcases z with ⟨u,w,y⟩;simp [Kstep]

theorem actual_K_group (v:Vec)(z:Ambient)(s t:ℂ):Kstep v (Kstep v z s) t=Kstep v z (s+t):=by
 apply Prod.ext
 · rfl
 apply Prod.ext
 · change z.2.1+2*s*bil v z.2.2+s^2*bil v v*z.1+2*t*bil v (fun i=>z.2.2 i+s*z.1*v i)+t^2*bil v v*z.1=z.2.1+2*(s+t)*bil v z.2.2+(s+t)^2*bil v v*z.1
   rw [bil_shift];ring
 · funext i
   change z.2.2 i+s*z.1*v i+t*z.1*v i=z.2.2 i+(s+t)*z.1*v i
   ring

theorem actual_fibre_center (z:Ambient)(Z:hyper z=1)(U:z.1≠0):
 Kstep (fun i=> -z.2.2 i/z.1) z 1=center z.1:=by
 let v:Vec:=fun i=> -z.2.2 i/z.1
 have Y:(Kstep v z 1).2.2=0:=by funext i;simp [Kstep,v];field_simp [U] <;> ring
 have G:hyper (Kstep v z 1)=1:=(genuine_K v z 1).trans Z
 change z.1*(Kstep v z 1).2.1-bil (Kstep v z 1).2.2 (Kstep v z 1).2.2=1 at G
 rw [Y] at G
 have E:z.1*(Kstep v z 1).2.1=1:=by simpa [bil] using G
 change Kstep v z 1=center z.1
 apply Prod.ext
 · rfl
 apply Prod.ext
 · change (Kstep v z 1).2.1=z.1⁻¹
   apply mul_left_cancel₀ U
   rwa [E,mul_inv_cancel₀ U]
 · exact Y

/-- Actual analytic continuation of the lowest-weight killing Ward. -/
def Lowest (F:Ambient→ℂ):Prop:=∀v z,hyper z=1→z.1≠0→HasDerivAt (fun t:ℂ=>F (Kstep v z t)) 0 0

theorem actual_K_constant (F:Ambient→ℂ)(W:Lowest F)(v:Vec)(z:Ambient)(Z:hyper z=1)(U:z.1≠0)(t:ℂ):
 F (Kstep v z t)=F z:=by
 have J (q:ℂ):HasDerivAt (fun p:ℂ=>F (Kstep v z p)) 0 q:=by
  have D:HasDerivAt (fun p:ℂ=>F (Kstep v (Kstep v z q) p)) 0 (q-q):=by
   simpa using W v (Kstep v z q) ((genuine_K v z q).trans Z) U
  have Jq:HasDerivAt (fun p:ℂ=>p-q) 1 q:=(hasDerivAt_id' q).sub_const q
  convert D.comp (h:=fun p:ℂ=>p-q) q Jq using 1
  · funext p;simp [Function.comp_def,id_eq,actual_K_group,show q+(p-q)=p by ring]
  · simp
 have E:=is_const_of_deriv_eq_zero (fun q=>(J q).differentiableAt) (fun q=>(J q).deriv) t 0
 simpa only [K_zero] using E

theorem actual_scalar_fibre (F:Ambient→ℂ)(W:Lowest F)(z:Ambient)(Z:hyper z=1)(U:z.1≠0):F z=F (center z.1):=by
 rw [←actual_fibre_center z Z U,actual_K_constant F W _ z Z U]

def boost (z:Ambient)(t:ℂ):Ambient:=(Complex.exp t*z.1,Complex.exp (-t)*z.2.1,z.2.2)
lemma boost_zero (z:Ambient):boost z 0=z:=by rcases z with ⟨u,w,y⟩;simp [boost]
lemma actual_boost_group (z:Ambient)(s t:ℂ):boost (boost z s) t=boost z (s+t):=by
 apply Prod.ext
 · simp [boost,Complex.exp_add];ring
 · apply Prod.ext
   · change Complex.exp (-t)*(Complex.exp (-s)*z.2.1)=Complex.exp (-(s+t))*z.2.1
     rw [show -(s+t)= -s + -t by ring,Complex.exp_add];ring
   · rfl
lemma actual_boost_hyper (z:Ambient)(s:ℂ):hyper (boost z s)=hyper z:=by
 unfold hyper boost
 rw [Complex.exp_neg]
 field_simp [Complex.exp_ne_zero s] <;>ring
lemma boost_nonzero (z:Ambient)(U:z.1≠0)(s:ℂ):(boost z s).1≠0:=mul_ne_zero (Complex.exp_ne_zero s) U

def Energy (F:Ambient→ℂ)(d:ℕ):Prop:=∀z,hyper z=1→z.1≠0→HasDerivAt (fun t:ℂ=>F (boost z t)) (-(d:ℂ)*F z) 0

theorem actual_boost_weight (F:Ambient→ℂ)(d:ℕ)(W:Energy F d)(z:Ambient)(Z:hyper z=1)(U:z.1≠0)(t:ℂ):
 Complex.exp ((d:ℂ)*t)*F (boost z t)=F z:=by
 have J (q:ℂ):HasDerivAt (fun p:ℂ=>F (boost z p)) (-(d:ℂ)*F (boost z q)) q:=by
  have D:HasDerivAt (fun p:ℂ=>F (boost (boost z q) p)) (-(d:ℂ)*F (boost z q)) (q-q):=by
   simpa using W (boost z q) ((actual_boost_hyper z q).trans Z) (boost_nonzero z U q)
  have Jq:HasDerivAt (fun p:ℂ=>p-q) 1 q:=(hasDerivAt_id' q).sub_const q
  convert D.comp (h:=fun p:ℂ=>p-q) q Jq using 1
  · funext p;simp [Function.comp_def,id_eq,actual_boost_group,show q+(p-q)=p by ring]
  · simp
 have K (q:ℂ):HasDerivAt (fun p:ℂ=>Complex.exp ((d:ℂ)*p)*F (boost z p)) 0 q:=by
  have A:HasDerivAt (fun p:ℂ=>Complex.exp ((d:ℂ)*p)) (Complex.exp ((d:ℂ)*q)*(d:ℂ)) q:=by
   simpa [id_eq] using ((hasDerivAt_id' q).const_mul (d:ℂ)).cexp
  convert A.mul (J q) using 1 <;> ring
 have E:=is_const_of_deriv_eq_zero (fun q=>(K q).differentiableAt) (fun q=>(K q).deriv) t 0
 simpa [boost_zero] using E

lemma boost_center_log {u:ℂ}(U:u≠0):boost (center 1) (Complex.log u)=center u:=by simp [boost,center,Complex.exp_neg,Complex.exp_log U]

theorem actual_lowest_shape (F:Ambient→ℂ)(d:ℕ)(K:Lowest F)(E:Energy F d)(z:Ambient)(Z:hyper z=1)(U:z.1≠0):
 F z=F (center 1)*(z.1^d)⁻¹:=by
 rw [actual_scalar_fibre F K z Z U]
 have T:=actual_boost_weight F d E (center 1) (center_hyper one_ne_zero) (by simp [center]) (Complex.log z.1)
 rw [boost_center_log U,Complex.exp_nat_mul,Complex.exp_log U] at T
 apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero d U)).2
 simpa [mul_comm] using T

/-- Real SO4 rotation of the selected highest weight plane, not R-symmetry. -/
def rotateY (θ:ℝ)(y:Vec):Vec:=![ (Real.cos θ:ℂ)*y 0-(Real.sin θ:ℂ)*y 1,(Real.sin θ:ℂ)*y 0+(Real.cos θ:ℂ)*y 1,y 2,y 3]
def rotate (z:Ambient)(θ:ℝ):Ambient:=(z.1,z.2.1,rotateY θ z.2.2)
theorem actual_rotate_hyper (z:Ambient)(θ:ℝ):hyper (rotate z θ)=hyper z:=by
 have T:(Real.cos θ:ℂ)^2+(Real.sin θ:ℂ)^2=1:=by exact_mod_cast Real.cos_sq_add_sin_sq θ
 simp [rotate,rotateY,hyper,bil,Fin.sum_univ_succ]
 rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
 linear_combination (z.2.2 0^2+z.2.2 1^2)*T
lemma rotate_center (u:ℂ)(θ:ℝ):rotate (center u) θ=center u:=by
 apply Prod.ext
 · rfl
 apply Prod.ext
 · rfl
 funext i;fin_cases i <;>simp [rotate,center,rotateY]
theorem actual_rotation_weight (y:Vec)(θ:ℝ):bil nullV (rotateY θ y)=Complex.exp ((θ:ℂ)*I)*bil nullV y:=by
 simp [bil,nullV,rotateY,Fin.sum_univ_succ,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
 ring_nf
 rw [I_sq]
 ring

def Spin (F:Ambient→ℂ)(l:ℕ):Prop:=∀z θ,hyper z=1→z.1≠0→F (rotate z θ)=Complex.exp ((l:ℂ)*(θ:ℂ)*I)*F z

theorem actual_spin_selection (F:Ambient→ℂ)(l:ℕ)(H:0<l)(K:Lowest F)(R:Spin F l)(z:Ambient)(Z:hyper z=1)(U:z.1≠0):F z=0:=by
 rw [actual_scalar_fibre F K z Z U]
 have J:(l:ℂ)≠0:=Nat.cast_ne_zero.mpr H.ne'
 have T:=R (center z.1) (Real.pi/(l:ℝ)) (center_hyper U) U
 have A:(l:ℂ)*((Real.pi/(l:ℝ):ℝ):ℂ)*I=(Real.pi:ℂ)*I:=by push_cast;field_simp [J]
 rw [rotate_center,A,Complex.exp_pi_mul_I] at T
 linear_combination T/2

/-- Directly ties the scalar Ward to the independently measured finite
Fock packet for any scalar local two-particle primary overlap. -/
theorem physical_contact_selection {ι:Type*}[Fintype ι][DecidableEq ι]
 (Q:MvPolynomial ι ℂ)(hQ:Q.IsHomogeneous 2)(f:ι→ℂ)(F:Ambient→ℂ)(l:ℕ)(H:0<l)(K:Lowest F)(R:Spin F l)(z:Ambient)(Z:hyper z=1)(U:z.1≠0)
 (A:annih f (annih f Q)=MvPolynomial.C (F z)):Gaussian.inner Q (fullNormal f Q)=0:=by
 rw [AdS5CFT4.Protected.GlobalBubbleContact.actual_full_contact f Q hQ (F z) A,actual_spin_selection F l H K R z Z U]
 simp

#print axioms actual_fibre_center
#print axioms actual_K_constant
#print axioms actual_lowest_shape
#print axioms actual_rotation_weight
#print axioms physical_contact_selection
end AdS5CFT4.Protected.GlobalPrimaryScalar
