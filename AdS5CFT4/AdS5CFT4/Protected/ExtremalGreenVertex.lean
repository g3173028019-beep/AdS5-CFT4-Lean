import AdS5CFT4.Protected.ExtremalSurfaceCurrent
import AdS5CFT4.Protected.DerivativeContactKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Extremal Green vertex before integration
Compute the *actual* covariant differential expression
K_m □(K_r K_q) − K_r K_q □K_m. Extremality cancels its undifferentiated
singular part. What remains is a strictly nonextremal shifted diagram with
short weights r+1,q+1. The product rule uses the four transverse directional
derivatives as well as the real radial derivative; no total divergence has
been discarded at the boundary. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Witten Witten.Contact
open scoped Topology
def onLine (F:ℝ→E4→ℝ) (z:ℝ) (X:E4) (i:Fin 4) (t:ℝ):ℝ:=F z (X+step i t)
def lap5 (F:ℝ→E4→ℝ) (z:ℝ) (X:E4):ℝ:=z^2*
 (deriv (deriv (fun t=>F t X)) z+∑i:Fin 4,deriv (deriv (onLine F z X i)) 0)-
 3*z*deriv (fun t=>F t X) z
def cross5 (F G:ℝ→E4→ℝ) (z:ℝ) (X:E4):ℝ:=z^2*
 (deriv (fun t=>F t X) z*deriv (fun t=>G t X) z+
 ∑i:Fin 4,deriv (onLine F z X i) 0*deriv (onLine G z X i) 0)
lemma first_mul {f g:ℝ→ℝ} {a:ℝ} (hf:ContDiffAt ℝ 2 f a) (hg:ContDiffAt ℝ 2 g a):
 deriv (fun t=>f t*g t) a=deriv f a*g a+f a*deriv g a:=
 (hf.differentiableAt (by decide)).hasDerivAt.mul (hg.differentiableAt (by decide)).hasDerivAt |>.deriv
lemma second_mul {f g:ℝ→ℝ} {a:ℝ} (hf:ContDiffAt ℝ 2 f a) (hg:ContDiffAt ℝ 2 g a):
 deriv (deriv (fun t=>f t*g t)) a=deriv (deriv f) a*g a+2*deriv f a*deriv g a+f a*deriv (deriv g) a:=by
 have e:=iteratedDeriv_fun_mul hf hg
 simp [Finset.sum_range_succ,iteratedDeriv_succ,Nat.choose] at e
 simpa [mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using e
lemma lines_at (f:ℝ→E4→ℝ) (z:ℝ) (X:E4) (i:Fin 4):onLine f z X i 0=f z X:=by
 have h:step i 0=0:=by apply norm_eq_zero.mp;rw [step,PiLp.norm_single];norm_num
 simp [onLine,h]
theorem lap_product (F G:ℝ→E4→ℝ) (z:ℝ) (X:E4)
 (fz:ContDiffAt ℝ 2 (fun t=>F t X) z) (gz:ContDiffAt ℝ 2 (fun t=>G t X) z)
 (fs:∀i,ContDiffAt ℝ 2 (onLine F z X i) 0) (gs:∀i,ContDiffAt ℝ 2 (onLine G z X i) 0):
 lap5 (fun t u=>F t u*G t u) z X=G z X*lap5 F z X+F z X*lap5 G z X+2*cross5 F G z X:=by
 have e (i:Fin 4):deriv (deriv (onLine (fun t u=>F t u*G t u) z X i)) 0=
   deriv (deriv (onLine F z X i)) 0*G z X+2*(deriv (onLine F z X i) 0*deriv (onLine G z X i) 0)+
   F z X*deriv (deriv (onLine G z X i)) 0:=by
   have e:=second_mul (fs i) (gs i)
   rw [lines_at,lines_at] at e
   convert e using 1 <;> first | rfl | ring
 unfold lap5 cross5
 rw [second_mul fz gz,first_mul fz gz];simp_rw [e]
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,←Finset.mul_sum];ring
def leg (k:ℝ) (a:E4) (z:ℝ) (X:E4):ℝ:=bulk k z X a
theorem smooth_vert (k:ℝ) (a X:E4) {z:ℝ} (hz:0<z):ContDiffAt ℝ 2 (fun t=>leg k a t X) z:=by
 unfold leg bulk genK
 fun_prop (disch:=first | exact hz.ne' | positivity)
theorem smooth_horiz (k:ℝ) (a X:E4) {z:ℝ} (hz:0<z) (i:Fin 4):
 ContDiffAt ℝ 2 (onLine (leg k a) z X i) 0:=by
 unfold onLine leg bulk genK;simp_rw [step_dist]
 apply contDiffAt_const.mul
 apply ContDiffAt.rpow_const_of_ne (by fun_prop)
 norm_num;positivity
lemma lap_leg (k:ℝ) (a X:E4) {z:ℝ} (hz:0<z):lap5 (leg k a) z X=k*(k-4)*bulk k z X a:=
 bulk_equation_gen 1 hz k X a
lemma cross_leg (r q:ℝ) (x y X:E4) {z:ℝ} (hz:0<z):
 cross5 (leg r x) (leg q y) z X=Four.Derivative.dot r q z X x y:=by
 have vert (k:ℝ) (a:E4):deriv (fun t=>leg k a t X) z=deriv (fun t=>Kraw k t X a) z:=by
   apply Filter.EventuallyEq.deriv_eq
   filter_upwards [lt_mem_nhds hz] with t h using (Four.Derivative.kpow h k X a).symm
 have horiz (k:ℝ) (a:E4) (i:Fin 4):onLine (leg k a) z X i=fun t=>Kraw k z (X+step i t) a:=by
   funext t;exact (Four.Derivative.kpow hz ..).symm
 unfold cross5 Four.Derivative.dot;rw [vert,vert];simp_rw [horiz]
def greenVertex (q r:ℝ) (x y w:E4) (Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*(leg (q+r) w Z.1 Z.2*lap5 (fun z X=>leg r x z X*leg q y z X) Z.1 Z.2-
 (leg r x Z.1 Z.2*leg q y Z.1 Z.2)*lap5 (leg (q+r) w) Z.1 Z.2)
theorem shifted_vertex {q r:ℝ} (x y w:E4) {Z:Point 4} (hz:0<Z.1):
 greenVertex q r x y w Z=(-4*q*r*dist x y^2)*density 1 q r x y w Z:=by
 unfold greenVertex
 rw [lap_product _ _ _ _ (smooth_vert _ _ _ hz) (smooth_vert _ _ _ hz) (smooth_horiz _ _ _ hz) (smooth_horiz _ _ _ hz),
   lap_leg _ _ _ hz,lap_leg _ _ _ hz,lap_leg _ _ _ hz,cross_leg _ _ _ _ _ hz,Four.Derivative.dot_identity hz]
 simp only [leg,bulk,←Four.Derivative.kpow hz,density,add_comm (1:ℝ) r,add_comm (1:ℝ) q];ring
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.shifted_vertex
