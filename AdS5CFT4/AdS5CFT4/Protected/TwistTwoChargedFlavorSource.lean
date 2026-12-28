import AdS5CFT4.Protected.Cubic3333OneLoopWard
import AdS5CFT4.Protected.StressTensorFreeFour
/-! A real flavor projection onto the charge-two scalar SL(2)
sector using four null sources, not the full mixed neutral twist
sector. The four independent coefficient derivatives pick
Tr(ZX), Tr(Z Xbar), Tr(Zbar Xbar), Tr(Zbar X). Each mixed source
has Gaussian unit norm after dividing by sqrt(2), so the
four-leg projection has a factor 1/4. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open MvPolynomial Complex Finset
open AdS5CFT4.Protected.CubicColor (wardProp contractedExchange actual_contracted_exchange)
open scoped Classical

abbrev Six:=Fin 6→ℂ
def dot(a b:Six):ℂ:=∑i:Fin 6,a i*b i
def Y1(t:ℂ):Six:=![1,I,t,I*t,0,0]
def Y2(s:ℂ):Six:=![1,I,s/2,-I*s/2,0,0]
def Y3(v:ℂ):Six:=![1/2,-I/2,v/2,-I*v/2,0,0]
def Y4(w:ℂ):Six:=![1/2,-I/2,w,I*w,0,0]

theorem null_sources(t s v w:ℂ):
 dot (Y1 t) (Y1 t)=0∧dot (Y2 s) (Y2 s)=0∧dot (Y3 v) (Y3 v)=0∧dot (Y4 w) (Y4 w)=0:=by
 norm_num [dot,Y1,Y2,Y3,Y4,Fin.sum_univ_succ]
 repeat' constructor <;> ring_nf <;> simp [I_sq] <;> ring

theorem original_pair_products(t s v w:ℂ):
 dot (Y1 t) (Y2 s)*dot (Y3 v) (Y4 w)=t*s*v*w ∧
 dot (Y1 t) (Y3 v)*dot (Y2 s) (Y4 w)=(1+t*v)*(1+s*w) ∧
 dot (Y1 t) (Y4 w)*dot (Y2 s) (Y3 v)=1:=by
 norm_num [dot,Y1,Y2,Y3,Y4,Fin.sum_univ_succ]
 repeat' constructor <;> ring_nf <;> simp [I_sq] <;> ring <;> simp

abbrev P:=MvPolynomial (Fin 4) ℝ
def A:P:=X 0*X 1*X 2*X 3
def B:P:=(1+X 0*X 2)*(1+X 1*X 3)
def mixedExtract(F:P):ℝ:=eval (fun _=>0) (pderiv 3 (pderiv 2 (pderiv 1 (pderiv 0 F))))

theorem mixed_norm_coeff:
 eval (fun _:Fin 4=>0) (pderiv 2 (pderiv 0 ((1+X 0*X 2:P)^2)))=2:=by
 norm_num [pow_two,pderiv_mul,map_add,pderiv_X,pderiv_one,Pi.single_apply]

def treePolynomial(d U V:ℝ):P:=
 A^2+(C U*B)^2+C (U/V)^2+C (4/d)*(A*(C U*B)+A*C (U/V)+(C U*B)*C (U/V))
def loopPolynomial(U V:ℝ):P:=
 C U*A^2+(C U*B)^2+C V*C (U/V)^2+C (V-U-1)*(A*(C U*B))+
 C (1-U-V)*(A*C (U/V))+C (U-V-1)*(C U*B)*C (U/V)

lemma actual_extracted_tree(d U V:ℝ):
 mixedExtract (treePolynomial d U V)/4=U^2+(1/d)*(U+U/V+U^2/V):=by
 norm_num [treePolynomial,mixedExtract,A,B,pow_two,pderiv_mul,map_add,pderiv_C,pderiv_X,pderiv_one,Pi.single_apply,
   map_add,map_mul,eval_C,eval_X]
 ring

lemma actual_extracted_loop(U V:ℝ):
 mixedExtract (loopPolynomial U V)/4=(4*U^2+(V-U-1)*U+(1-U-V)*U/V+(U-V-1)*U^2/V)/4:=by
 norm_num [loopPolynomial,mixedExtract,A,B,pow_two,pderiv_mul,map_add,pderiv_C,pderiv_X,pderiv_one,Pi.single_apply,
   map_add,map_mul,eval_C,eval_X]
 ring

lemma adjoint_loop2_color{N:ℕ}(hN:2≤N):
 (-(2:ℂ)^4*contractedExchange N)/((2:ℂ)*((N:ℂ)^2-1))^2=
 -(8:ℂ)*N/((N:ℂ)^2-1):=by
 rw [actual_contracted_exchange (by omega)]
 have H:(2:ℝ)≤N:=by exact_mod_cast hN
 have Q:(N:ℂ)^2-1≠0:=by exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 field_simp [Q]
 ring

#print axioms original_pair_products
#print axioms actual_extracted_tree
#print axioms actual_extracted_loop
#print axioms adjoint_loop2_color
end AdS5CFT4.Protected.HighSpin.FiniteOPE
