import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! Actual complexified ambient AdS isometry flows. The null
raising direction has no trace term in its transverse power.
These are literal tangent transformations of UV−Y·Y, not an
assumed collinear descendant action. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Finset Complex
abbrev Vec:=Fin 4→ℂ
abbrev Ambient := ℂ × ℂ × Vec
def bil(v w:Vec):ℂ:=∑i,v i*w i
def hyper(z:Ambient):ℂ:=z.1*z.2.1-bil z.2.2 z.2.2
def Pstep(v:Vec)(z:Ambient)(t:ℂ):Ambient:=
 (z.1-2*t*bil v z.2.2+t^2*bil v v*z.2.1,z.2.1,fun i=>z.2.2 i-t*z.2.1*v i)
def Kstep(v:Vec)(z:Ambient)(t:ℂ):Ambient:=
 (z.1,z.2.1+2*t*bil v z.2.2+t^2*bil v v*z.1,fun i=>z.2.2 i+t*z.1*v i)

lemma bil_comm(v w:Vec):bil v w=bil w v:=by unfold bil;apply sum_congr rfl;intro i _;ring
lemma bil_shift(v w:Vec)(z:ℂ):
 bil v (fun i=>w i+z*v i)=bil v w+z*bil v v:=by
 unfold bil
 simp only [mul_add,sum_add_distrib,←mul_sum]
 congr 1
 rw [mul_sum]
 apply sum_congr rfl;intro i _;ring
lemma square_shift(v w:Vec)(z:ℂ):
 bil (fun i=>w i+z*v i) (fun i=>w i+z*v i)=
 bil w w+2*z*bil v w+z^2*bil v v:=by
 unfold bil
 rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 apply sum_congr rfl;intro i _;ring

theorem genuine_P(v:Vec)(z:Ambient)(t:ℂ):hyper (Pstep v z t)=hyper z:=by
 unfold hyper Pstep
 have J:=square_shift v z.2.2 (-t*z.2.1)
 simp only [neg_mul] at J
 rw [show (fun i=>z.2.2 i-t*z.2.1*v i)=(fun i=>z.2.2 i+(-t*z.2.1)*v i) by funext i;ring]
 rw [square_shift];ring
theorem genuine_K(v:Vec)(z:Ambient)(t:ℂ):hyper (Kstep v z t)=hyper z:=by
 unfold hyper Kstep
 rw [square_shift];ring

def nullV:Vec:=![1,I,0,0]
theorem nullV_sq:bil nullV nullV=0:=by
 norm_num [bil,nullV,Fin.sum_univ_succ,Complex.I_sq]

theorem actual_null_unchanged(v:Vec)(z:Ambient)(nv:bil v v=0)(t:ℂ):
 bil v (Pstep v z t).2.2=bil v z.2.2 ∧ (Pstep v z t).1=z.1-2*t*bil v z.2.2:=by
 constructor
 · unfold Pstep
   rw [show (fun i=>z.2.2 i-t*z.2.1*v i)=(fun i=>z.2.2 i+(-t*z.2.1)*v i) by funext i;ring,
     bil_shift,nv]
   ring
 · simp [Pstep,nv]

theorem K_transverse(v w:Vec)(z:Ambient)(t:ℂ):
 bil v (Kstep w z t).2.2=bil v z.2.2+t*z.1*bil v w:=by
 unfold bil Kstep
 simp only [mul_add,sum_add_distrib]
 congr 1
 rw [mul_sum]
 apply sum_congr rfl;intro i _;ring

#print axioms genuine_P
#print axioms genuine_K
#print axioms actual_null_unchanged
end AdS5CFT4.Protected.GlobalContactSpin
