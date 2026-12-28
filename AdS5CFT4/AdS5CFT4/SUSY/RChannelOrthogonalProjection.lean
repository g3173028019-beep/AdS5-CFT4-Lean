import AdS5CFT4.SUSY.RChannelLegendreNorm
import AdS5CFT4.SUSY.RChannelDeterminant

/-! Actual two-root R-harmonic weighted Gram measure
(α−β)^2 dα dβ on the real unit square. The Vandermonde
factor exactly converts the true polynomial harmonic to
the original antisymmetrized Legendre determinant,
including the coincident-root locus. -/
noncomputable section
open Polynomial MeasureTheory
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.RChannel

def legv(n:ℕ)(x:ℝ):ℝ:=(realLeg n).eval x
lemma leg_real(n:ℕ)(x:ℝ):(leg n).eval (x:ℂ)=(legv n x:ℂ):=by
 rw [←realLeg_map]
 rw [eval_map]
 change (realLeg n).eval₂ Complex.ofRealHom (Complex.ofRealHom x)=Complex.ofRealHom ((realLeg n).eval x)
 exact eval₂_hom _ _
lemma moment_sub(p q:ℝ[X]):moment (p-q)=moment p-moment q:=by
 simp only [moment,eval_sub]
 exact intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
lemma gram_subL(p q r:ℝ[X]):gram (p-q) r=gram p r-gram q r:=by
 unfold gram;rw [sub_mul,moment_sub]
lemma gram_subR(p q r:ℝ[X]):gram p (q-r)=gram p q-gram p r:=by
 unfold gram;rw [mul_sub,moment_sub]

def realHarm(n m:ℕ)(a b:ℝ):ℝ:=((harmonic n m).evalEval (a:ℂ) (b:ℂ)).re
def realDet(n m:ℕ)(a b:ℝ):ℝ:=
 legv (n+1) a*legv m b-legv m a*legv (n+1) b

lemma weighted_real(n m:ℕ)(a b:ℝ):(a-b)*realHarm n m a b=realDet n m a b:=by
 have E:=congrArg (fun p:P=>p.evalEval (a:ℂ) (b:ℂ)) (fact n m)
 simp only [det,evalEval_sub,evalEval_mul,evalEval_C,evalEval_map_C,diff,ax,bx,eval_X,evalEval_X,leg_real] at E
 have H:=congrArg Complex.re E
 simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_mul] at H
 simpa [realHarm,realDet] using H.symm

def detPoly(n m:ℕ)(a:ℝ):ℝ[X]:=
 C (legv (n+1) a)*realLeg m-C (legv m a)*realLeg (n+1)
lemma detPoly_read(n m:ℕ)(a b:ℝ):(detPoly n m a).eval b=realDet n m a b:=by
 simp [detPoly,realDet,legv]

def weightedGram(n m p q:ℕ):ℝ:=
 ∫ a in (0:ℝ)..1,∫ b in (0:ℝ)..1,(a-b)^2*realHarm n m a b*realHarm p q a b

lemma inner_actual(n m p q:ℕ)(a:ℝ):
 (∫ b in (0:ℝ)..1,(a-b)^2*realHarm n m a b*realHarm p q a b)=
 gram (detPoly n m a) (detPoly p q a):=by
 unfold gram moment
 apply intervalIntegral.integral_congr
 intro b _
 dsimp only
 rw [eval_mul,detPoly_read,detPoly_read,←weighted_real,←weighted_real]
 ring

lemma inner_expanded(n m p q:ℕ)(a:ℝ):
 gram (detPoly n m a) (detPoly p q a)=
 legv (n+1) a*legv (p+1) a*gram (realLeg m) (realLeg q)
 -legv (n+1) a*legv q a*gram (realLeg m) (realLeg (p+1))
 -legv m a*legv (p+1) a*gram (realLeg (n+1)) (realLeg q)
 +legv m a*legv q a*gram (realLeg (n+1)) (realLeg (p+1)):=by
 simp only [detPoly,gram_subL,gram_subR,gram_constL,gram_constR]
 ring

theorem determinant_gram(n m p q:ℕ):
 weightedGram n m p q=
 2*(gram (realLeg (n+1)) (realLeg (p+1))*gram (realLeg m) (realLeg q)-
   gram (realLeg (n+1)) (realLeg q)*gram (realLeg m) (realLeg (p+1))):=by
 unfold weightedGram
 simp_rw [inner_actual,inner_expanded]
 have H(i j:ℕ)(c:ℝ):(fun a=>legv i a*legv j a*c)=(fun a=>(C c*(realLeg i*realLeg j)).eval a):=by
   funext a;simp [legv];ring
 rw [show (fun a=>legv (n+1) a*legv (p+1) a*gram (realLeg m) (realLeg q)-
  legv (n+1) a*legv q a*gram (realLeg m) (realLeg (p+1))-
  legv m a*legv (p+1) a*gram (realLeg (n+1)) (realLeg q)+
  legv m a*legv q a*gram (realLeg (n+1)) (realLeg (p+1)))=
 (fun a=>
  ((C (gram (realLeg m) (realLeg q))*(realLeg (n+1)*realLeg (p+1)))-
   (C (gram (realLeg m) (realLeg (p+1)))*(realLeg (n+1)*realLeg q))-
   (C (gram (realLeg (n+1)) (realLeg q))*(realLeg m*realLeg (p+1)))+
   (C (gram (realLeg (n+1)) (realLeg (p+1)))*(realLeg m*realLeg q))).eval a) by
   funext a;simp [legv];ring]
 change moment _=_
 have A(p q:ℝ[X]):moment (p+q)=moment p+moment q:=by
   simp only [moment,eval_add]
   exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
 simp only [moment_sub,moment_const,A,gram]
 ring

/-- Exact physical polynomial harmonic orthogonality. -/
theorem harmonic_orthonormal(n m p q:ℕ)(hm:m≤n)(hq:q≤p):
 weightedGram n m p q=
 if n=p∧m=q then 2/((2*(n:ℝ)+3)*(2*(m:ℝ)+1)) else 0:=by
 rw [determinant_gram]
 have Z:gram (realLeg (n+1)) (realLeg q)*gram (realLeg m) (realLeg (p+1))=0:=by
  by_cases E:n+1=q
  · rw [leg_orthogonal m (p+1) (by omega),mul_zero]
  · rw [leg_orthogonal _ _ E,zero_mul]
 rw [Z,sub_zero]
 by_cases E:n=p
 · subst p
   by_cases F:m=q
   · subst q;rw [if_pos ⟨rfl,rfl⟩,leg_norm,leg_norm]
     push_cast
     rw [show 2*((n:ℝ)+1)+1=2*(n:ℝ)+3 by ring]
     field_simp [(by positivity : (2*(n:ℝ)+3)≠0),(by positivity : (2*(m:ℝ)+1)≠0)] <;>ring
   · rw [if_neg (by simp [F]),leg_orthogonal m q F,mul_zero,mul_zero]
 · have W:n+1≠p+1:=by omega
   rw [if_neg (by simp [E]),leg_orthogonal _ _ W,zero_mul,mul_zero]
#print axioms weighted_real
#print axioms harmonic_orthonormal
end AdS5CFT4.SUSY.RChannel
