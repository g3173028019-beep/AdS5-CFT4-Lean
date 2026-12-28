import AdS5CFT4.SUSY.ProjectiveCasimirHighest

/-! Physical compact Borel weights and Casimir eigenvalue. The
trace-zero internal weight vector is obtained from the three
A3 Dynkin differences. The even tM(1,0),tP(0,1) means are
−Δ/2,+Δ/2, and neighboring eigenvalue differences are the
two actual compact spin weights 2jW,2jE. This yields the
standard superconformal eigenvalue including the +4Δ term
from the odd roots. Compare Bissi–Łukowski 1508.02391 (23). -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open BigOperators

def r0(a b c:ℂ):ℂ:=(3*a+2*b+c)/4
def r1(a b c:ℂ):ℂ:=(-a+2*b+c)/4
def r2(a b c:ℂ):ℂ:=(-a-2*b+c)/4
def r3(a b c:ℂ):ℂ:=(-a-2*b-3*c)/4
def weight(Δ jW jE a b c:ℂ):I→ℂ:=
 ![-Δ/2+jW,-Δ/2-jW,r0 a b c,r1 a b c,r2 a b c,r3 a b c,Δ/2+jE,Δ/2-jE]

def C_R_twice(a b c:ℂ):ℂ:=
 a*(a+2)/2+c*(c+2)/2+(2*b+a+c)^2/4+2*(2*b+a+c)
theorem weight_read(Δ jW jE a b c:ℂ):
 (∑i:I,weight Δ jW jE a b c i)=0∧
 weight Δ jW jE a b c 0-weight Δ jW jE a b c 1=2*jW∧
 weight Δ jW jE a b c 6-weight Δ jW jE a b c 7=2*jE∧
 (weight Δ jW jE a b c 6+weight Δ jW jE a b c 7-
    weight Δ jW jE a b c 0-weight Δ jW jE a b c 1)/2=Δ∧
 weight Δ jW jE a b c 2-weight Δ jW jE a b c 3=a∧
 weight Δ jW jE a b c 3-weight Δ jW jE a b c 4=b∧
 weight Δ jW jE a b c 4-weight Δ jW jE a b c 5=c:=by
 norm_num [weight,r0,r1,r2,r3,Fin.sum_univ_succ]
 constructor <;>try ring
 all_goals (repeat' constructor) <;>ring

theorem eigen_read(Δ jW jE a b c:ℂ):
 highestEigen (weight Δ jW jE a b c)=
 Δ*(Δ+4)+2*jW*(jW+1)+2*jE*(jE+1)-C_R_twice a b c:=by
 norm_num [highestEigen,eigTerm,weight,r0,r1,r2,r3,sign,odd,Fin.sum_univ_succ,C_R_twice]
 ring

variable {V:Type*}[AddCommGroup V][Module ℂ V]
theorem actual_superCasimir(R:Rep V)(v:V)(Δ jW jE a b c:ℂ)
 (p:Highest R v (weight Δ jW jE a b c)):
 casimir R v=(Δ*(Δ+4)+2*jW*(jW+1)+2*jE*(jE+1)-C_R_twice a b c) • v:=by
 rw [casimir_highest p,eigen_read]
theorem stress_singlet(R:Rep V)(v:V)(Δ ℓ:ℂ)
 (p:Highest R v (weight Δ (ℓ/2) (ℓ/2) 0 0 0)):
 casimir R v=(Δ*(Δ+4)+ℓ*(ℓ+2)) • v:=by
 rw [actual_superCasimir R v Δ (ℓ/2) (ℓ/2) 0 0 0 p]
 congr 1
 unfold C_R_twice
 ring

#print axioms weight_read
#print axioms eigen_read
#print axioms actual_superCasimir
#print axioms stress_singlet
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
