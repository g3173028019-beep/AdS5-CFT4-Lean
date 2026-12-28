import AdS5CFT4.SUSY.RChannelInvariantJets
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! The literal second Taylor jet of a simultaneous orthogonal
pair rotation. Use polynomial paths u+t J u+t² J²u/2, which
are the actual exponential jets through degree two. Prove
the normalized sigma jet by clearing the nonzero denominator
coefficientwise, rather than assigning derivatives to an
unrelated formal variable. -/
noncomputable section
open Polynomial BigOperators
namespace AdS5CFT4.SUSY.RChannel
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def jet(a b c:ℂ):ℂ[X]:=C a+C b*X+C c*X^2
lemma jet0(a b c:ℂ):(jet a b c).coeff 0=a:=by simp [jet,coeff_C_mul,coeff_X_pow]
lemma jet1(a b c:ℂ):(jet a b c).coeff 1=b:=by simp [jet,coeff_C_mul,coeff_X_pow]
lemma jet2(a b c:ℂ):(jet a b c).coeff 2=c:=by simp [jet,coeff_C_mul,coeff_X_pow]
lemma mul1(f g:ℂ[X]):(f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0:=by
 have E:(Finset.antidiagonal 1:Finset (ℕ×ℕ))={(0,1),(1,0)}:=by decide
 rw [coeff_mul,E]
 simp
lemma mul2(f g:ℂ[X]):(f*g).coeff 2=
 f.coeff 0*g.coeff 2+f.coeff 1*g.coeff 1+f.coeff 2*g.coeff 0:=by
 have E:(Finset.antidiagonal 2:Finset (ℕ×ℕ))={(0,2),(1,1),(2,0)}:=by decide
 rw [coeff_mul,E]
 simp [add_assoc]

def path(i j:ι)(u:Vec ι):ι→ℂ[X]:=fun k=>jet (u k) (rot i j u k) (rot i j (rot i j u) k/2)
def constPath(u:Vec ι):ι→ℂ[X]:=fun k=>C (u k)
def pathDot(u v:ι→ℂ[X]):ℂ[X]:=∑k:ι,u k*v k
lemma path_fixed0(i j:ι)(u v:Vec ι):(pathDot (path i j u) (constPath v)).coeff 0=dot u v:=by
 unfold pathDot path constPath dot dotProduct
 simp [finsetSum_coeff,coeff_mul_C,jet0]
lemma path_fixed1(i j:ι)(u v:Vec ι):(pathDot (path i j u) (constPath v)).coeff 1=G i j u v:=by
 unfold pathDot path constPath
 simp only [finsetSum_coeff,coeff_mul_C,jet1]
 exact rot_dot i j u v
lemma path_fixed2(i j:ι)(u v:Vec ι):(pathDot (path i j u) (constPath v)).coeff 2=
 dot (rot i j (rot i j u)) v/2:=by
 unfold pathDot path constPath dot dotProduct
 simp only [finsetSum_coeff,coeff_mul_C,jet2]
 simp_rw [div_mul_eq_mul_div]
 rw [←Finset.sum_div]

lemma pair0(i j:ι)(u v:Vec ι):(pathDot (path i j u) (path i j v)).coeff 0=dot u v:=by
 unfold pathDot path dot dotProduct
 simp [finsetSum_coeff,jet0]
lemma pair1(i j:ι)(u v:Vec ι):(pathDot (path i j u) (path i j v)).coeff 1=0:=by
 unfold pathDot path
 simp only [finsetSum_coeff,mul1,jet0,jet1,Finset.sum_add_distrib]
 have E:dot u (rot i j v)+dot (rot i j u) v=0:=by
  rw [add_comm];exact (pair_denominator i j u v).1
 exact E
lemma pair2(i j:ι)(u v:Vec ι):(pathDot (path i j u) (path i j v)).coeff 2=0:=by
 unfold pathDot path
 simp only [finsetSum_coeff,mul2,jet0,jet1,jet2,Finset.sum_add_distrib]
 simp_rw [div_mul_eq_mul_div,←mul_div_assoc,←Finset.sum_div]
 have E:= (pair_denominator i j u v).2
 change dot u (rot i j (rot i j v))/2+dot (rot i j u) (rot i j v)+
  dot (rot i j (rot i j u)) v/2=0
 linear_combination E/2

def numPath(i j:ι)(u v w z:Vec ι):ℂ[X]:=
 pathDot (path i j u) (constPath w)*pathDot (path i j v) (constPath z)
def denPath(i j:ι)(u v w z:Vec ι):ℂ[X]:=
 pathDot (path i j u) (path i j v)*C (dot w z)
def normalizedJet(i j:ι)(u v w z:Vec ι):ℂ[X]:=
 jet (sig u v w z) (dsig i j u v w z) (ddsig i j u v w z/2)

theorem actual_normalized_jet(i j:ι)(u v w z:Vec ι)(hn:N u v w z≠0):
 ∀k:ℕ,k≤2→(numPath i j u v w z-denPath i j u v w z*normalizedJet i j u v w z).coeff k=0:=by
 have a0:(denPath i j u v w z).coeff 0=N u v w z:=by simp [denPath,pair0,N]
 have a1:(denPath i j u v w z).coeff 1=0:=by simp [denPath,coeff_mul_C,pair1]
 have a2:(denPath i j u v w z).coeff 2=0:=by simp [denPath,coeff_mul_C,pair2]
 intro k hk
 interval_cases k
 · simp only [coeff_sub,mul_coeff_zero,numPath,path_fixed0,a0,normalizedJet,jet0]
   unfold sig
   field_simp [hn] <;>ring
 · simp only [coeff_sub,mul1,numPath,path_fixed0,path_fixed1,a0,a1,normalizedJet,jet0,jet1,zero_mul,add_zero]
   unfold dsig
   field_simp [hn]
   ring
 · simp only [coeff_sub,mul2,numPath,path_fixed0,path_fixed1,path_fixed2,a0,a1,a2,normalizedJet,jet0,jet1,jet2,zero_mul,add_zero]
   unfold ddsig
   field_simp [hn]
   ring

#print axioms pair1
#print axioms pair2
#print axioms actual_normalized_jet
end AdS5CFT4.SUSY.RChannel
