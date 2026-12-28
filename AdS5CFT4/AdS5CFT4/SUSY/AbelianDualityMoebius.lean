import AdS5CFT4.SUSY.AbelianDualityLegendre
/-! Actual real electromagnetic field/dual-field doublet.
SL(2,R) is the local classical transformation; integer
matrix and chosen flux lattice are separate global issues.
The original canonical dual-form convention G=(H,−D)
fixes signs. Tau'= (a tau+b)/(c tau+d) and both real field
rows are computed independently. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.AbelianDual
structure SL where
 a:ℝ
 b:ℝ
 c:ℝ
 d:ℝ
 det_one:a*d-b*c=1
def reDen(M:SL)(x:ℝ):ℝ:=M.c*x+M.d
def imDen(M:SL)(y:ℝ):ℝ:=M.c*y
def denSq(M:SL)(x y:ℝ):ℝ:=(reDen M x)^2+(imDen M y)^2
lemma den_pos(M:SL)(x:ℝ){y:ℝ}(hy:0<y):0<denSq M x y:=by
 by_cases hc:M.c=0
 · have hd:M.d≠0:=by
    intro h;have :=M.det_one;simp [hc,h] at this
   simp [denSq,reDen,imDen,hc]
   exact sq_pos_of_ne_zero hd
 · have hv:imDen M y≠0:=mul_ne_zero hc hy.ne'
   unfold denSq;positivity
def newX(M:SL)(x y:ℝ):ℝ:=((M.a*x+M.b)*reDen M x+M.a*y*imDen M y)/denSq M x y
def newY(M:SL)(x y:ℝ):ℝ:=y/denSq M x y
def tau(x y:ℝ):ℂ:=(x:ℂ)+Complex.I*(y:ℂ)
lemma tau_read(x y:ℝ):(tau x y).re=x∧(tau x y).im=y:=by simp [tau]
theorem actual_tau(M:SL)(x:ℝ){y:ℝ}(h:0<y):
 tau (newX M x y) (newY M x y)=
 ((M.a:ℂ)*tau x y+(M.b:ℂ))/((M.c:ℂ)*tau x y+(M.d:ℂ)):=by
 have A:((M.a:ℂ)*tau x y+(M.b:ℂ)).re=M.a*x+M.b:=by simp [tau,Complex.mul_re]
 have B:((M.a:ℂ)*tau x y+(M.b:ℂ)).im=M.a*y:=by simp [tau,Complex.mul_im]
 have C:((M.c:ℂ)*tau x y+(M.d:ℂ)).re=reDen M x:=by simp [tau,reDen,Complex.mul_re]
 have D:((M.c:ℂ)*tau x y+(M.d:ℂ)).im=imDen M y:=by simp [tau,imDen,Complex.mul_im]
 have S:Complex.normSq ((M.c:ℂ)*tau x y+(M.d:ℂ))=denSq M x y:=by
  rw [Complex.normSq_apply,C,D,denSq];ring
 apply Complex.ext
 · rw [(tau_read _ _).1,Complex.div_re,A,B,C,D,S,newX,←add_div]
 · rw [(tau_read _ _).2,Complex.div_im,A,B,C,D,S,newY,←sub_div]
   congr 1
   unfold reDen imDen
   linear_combination -y*M.det_one
def newE(M:SL)(x y:ℝ)(E B:V)(i:Fin 3):ℝ:=reDen M x*E i+imDen M y*B i
def newB(M:SL)(x y:ℝ)(E B:V)(i:Fin 3):ℝ:=reDen M x*B i-imDen M y*E i
theorem actual_Fprime(M:SL)(x y:ℝ)(E B:V)(i j:Ix):
 form (newE M x y E B) (newB M x y E B) i j=
 M.c*dualForm x y E B i j+M.d*form E B i j:=by
 rw [actual_dual_form]
 cases i <;>cases j <;>simp [form,newE,newB,reDen,imDen,Fin.sum_univ_three] <;>ring
lemma actual_re_relation(M:SL)(x:ℝ){y:ℝ}(h:0<y):
 newX M x y*reDen M x-newY M x y*imDen M y=M.a*x+M.b:=by
 unfold newX newY
 rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div]
 apply (div_eq_iff (den_pos M x h).ne').2
 unfold denSq reDen imDen
 linear_combination (M.c*y^2)*M.det_one
lemma actual_im_relation(M:SL)(x:ℝ){y:ℝ}(h:0<y):
 newX M x y*imDen M y+newY M x y*reDen M x=M.a*y:=by
 unfold newX newY
 rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
 apply (div_eq_iff (den_pos M x h).ne').2
 unfold denSq reDen imDen
 linear_combination -(y*(M.c*x+M.d))*M.det_one
theorem actual_Gprime(M:SL)(x:ℝ){y:ℝ}(h:0<y)(E B:V)(i j:Ix):
 dualForm (newX M x y) (newY M x y) (newE M x y E B) (newB M x y E B) i j=
 M.a*dualForm x y E B i j+M.b*form E B i j:=by
 have A:=actual_re_relation M x h
 have C:=actual_im_relation M x h
 have J:∀i:Fin 3,(newX M x y*newE M x y E B i+newY M x y*newB M x y E B i)=
  M.a*(x*E i+y*B i)+M.b*E i:=by
   intro i;unfold newE newB
   linear_combination E i*A+B i*C
 have K:∀i:Fin 3,(newX M x y*newB M x y E B i-newY M x y*newE M x y E B i)=
  M.a*(x*B i-y*E i)+M.b*B i:=by
   intro i;unfold newE newB
   linear_combination B i*A-E i*C
 rw [actual_dual_form,actual_dual_form]
 cases i <;>cases j <;>simp [form,J,K,Fin.sum_univ_three] <;>ring
theorem actual_pair_sum(M:SL)(x y:ℝ)(E B:V)(i j:Fin 3):
 newE M x y E B i*newE M x y E B j+newB M x y E B i*newB M x y E B j=
 denSq M x y*(E i*E j+B i*B j):=by
 unfold newE newB denSq;ring
theorem actual_cross_pair(M:SL)(x y:ℝ)(E B:V)(i j:Fin 3):
 newE M x y E B i*newB M x y E B j-newE M x y E B j*newB M x y E B i=
 denSq M x y*(E i*B j-E j*B i):=by
 unfold newE newB denSq;ring
theorem actual_H_invariant(M:SL)(x:ℝ){y:ℝ}(h:0<y)(E B:V):
 legendreH (newX M x y) (newY M x y) (newE M x y E B) (newB M x y E B)=
 legendreH x y E B:=by
 rw [actual_Hamiltonian,actual_Hamiltonian]
 unfold dot
 rw [←Finset.sum_add_distrib]
 simp_rw [actual_pair_sum]
 rw [←Finset.mul_sum,Finset.sum_add_distrib,newY]
 field_simp [(den_pos M x h).ne']
#print axioms actual_tau
#print axioms actual_Fprime
#print axioms actual_Gprime
#print axioms actual_H_invariant
end AdS5CFT4.SUSY.AbelianDual
