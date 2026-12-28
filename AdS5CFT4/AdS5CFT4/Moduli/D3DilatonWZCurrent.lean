import AdS5CFT4.Moduli.D3DilatonEulerDensity
/-! Actual local dilaton total-derivative identities used in the
Euler transgression integration by parts. Third derivatives are
genuine coordinate derivatives and commute by an explicit smooth
field premise. The boundary flux conditions will be exposed in
the integrated theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Finset
open scoped BigOperators
structure ThirdJet(T:Scalar4) where
  D3:Vec→Ix→Ix→Ix→ℝ
  actual:∀x i j k,HasDerivAt (fun t=>T.h (Function.update x i t) j k) (D3 x i j k) (x i)
  commute:∀x i j,D3 x i j j=D3 x j j i

def Afield(T:Scalar4)(x:Vec):ℝ:=minkNorm (T.d x)
def Dfield(T:Scalar4)(x:Vec):ℝ:=box (T.h x)
def Bfield(T:Scalar4)(x:Vec):ℝ:=mixedHess (T.d x) (T.h x)
def HessField(T:Scalar4)(x:Vec):ℝ:=hessNorm (T.h x)
def eulerCurrentV(T:Scalar4)(x:Vec)(i:Ix):ℝ:=sign i*(Dfield T x*T.d x i-
    ∑j:Ix,sign j*(T.h x i j*T.d x j))
def eulerCurrentW(T:Scalar4)(x:Vec)(i:Ix):ℝ:=sign i*Afield T x*T.d x i
def divergence(v:Vec→Vec)(x:Vec):ℝ:=∑i:Ix,cPartial i (fun y=>v y i) x

theorem actual_D_deriv(T:Scalar4)(J:ThirdJet T)(x:Vec)(i:Ix):
    HasDerivAt (fun t=>Dfield T (Function.update x i t))
      (∑j:Ix,sign j*J.D3 x i j j) (x i):=by
  unfold Dfield box
  exact HasDerivAt.fun_sum (u:=univ) (fun j _=>(J.actual x i j j).const_mul (sign j))

theorem actual_A_deriv(T:Scalar4)(x:Vec)(i:Ix):
    HasDerivAt (fun t=>Afield T (Function.update x i t))
      (2*∑j:Ix,sign j*T.h x i j*T.d x j) (x i):=by
  unfold Afield minkNorm
  have h(j:Ix):HasDerivAt (fun t=>sign j*(T.d (Function.update x i t) j)^2)
      (2*(sign j*T.h x i j*T.d x j)) (x i):=by
    have h:=((T.second x i j).pow 2).const_mul (sign j)
    apply h.congr_deriv
    simp [Function.update_eq_self]
    ring
  simpa [mul_sum] using HasDerivAt.fun_sum (u:=univ) (fun j _=>h j)

def Vjet(T:Scalar4)(J:ThirdJet T)(x:Vec)(i:Ix):ℝ:=sign i*((∑j:Ix,sign j*J.D3 x i j j)*T.d x i+
    Dfield T x*T.h x i i-
    ∑j:Ix,sign j*(J.D3 x i i j*T.d x j+(T.h x i j)^2))
def Wjet(T:Scalar4)(x:Vec)(i:Ix):ℝ:=sign i*((2*∑j:Ix,sign j*T.h x i j*T.d x j)*T.d x i+
    Afield T x*T.h x i i)

theorem true_V_deriv(T:Scalar4)(J:ThirdJet T)(x:Vec)(i:Ix):
    HasDerivAt (fun t=>eulerCurrentV T (Function.update x i t) i) (Vjet T J x i) (x i):=by
  have a:=(actual_D_deriv T J x i).fun_mul (T.second x i i)
  have b(j:Ix):HasDerivAt (fun t=>sign j*(T.h (Function.update x i t) i j*T.d (Function.update x i t) j))
      (sign j*(J.D3 x i i j*T.d x j+(T.h x i j)^2)) (x i):=by
    apply (((J.actual x i i j).fun_mul (T.second x i j)).const_mul (sign j)).congr_deriv
    simp [Function.update_eq_self,pow_two]
  have B:=HasDerivAt.fun_sum (u:=univ) (fun j _=>b j)
  apply (a.fun_sub B |>.const_mul (sign i)).congr_deriv
  unfold Vjet
  simp [Function.update_eq_self]

theorem true_W_deriv(T:Scalar4)(x:Vec)(i:Ix):
    HasDerivAt (fun t=>eulerCurrentW T (Function.update x i t) i) (Wjet T x i) (x i):=by
  convert (((actual_A_deriv T x i).fun_mul (T.second x i i)).const_mul (sign i)) using 1
  · funext t;unfold eulerCurrentW;ring
  · simp [Wjet,Function.update_eq_self]

theorem div_V(T:Scalar4)(J:ThirdJet T)(x:Vec):
    divergence (eulerCurrentV T) x=(Dfield T x)^2-HessField T x:=by
  unfold divergence cPartial
  simp_rw [(true_V_deriv T J x _).deriv]
  have C:(∑i:Ix,sign i*((∑j:Ix,sign j*J.D3 x i j j)*T.d x i))=
      ∑i:Ix,sign i*(∑j:Ix,sign j*(J.D3 x i i j*T.d x j)):=by
    calc
      _=∑i:Ix,∑j:Ix,sign i*sign j*J.D3 x i j j*T.d x i:=by
        apply sum_congr rfl;intro i _
        rw [sum_mul,mul_sum];apply sum_congr rfl;intro j _;ring
      _=∑j:Ix,∑i:Ix,sign i*sign j*J.D3 x i j j*T.d x i:=sum_comm
      _=_:=by
        apply sum_congr rfl;intro j _
        rw [mul_sum];apply sum_congr rfl;intro i _
        rw [J.commute x i j];ring
  have e(i:Ix):Vjet T J x i=
      sign i*((∑j:Ix,sign j*J.D3 x i j j)*T.d x i)+sign i*(Dfield T x*T.h x i i)-
      sign i*(∑j:Ix,sign j*(J.D3 x i i j*T.d x j+(T.h x i j)^2)):=by unfold Vjet;ring
  change (∑i:Ix,Vjet T J x i)=_
  rw [show (∑i:Ix,Vjet T J x i)=
      ∑i:Ix,(sign i*((∑j:Ix,sign j*J.D3 x i j j)*T.d x i)+sign i*(Dfield T x*T.h x i i)-
      sign i*(∑j:Ix,sign j*(J.D3 x i i j*T.d x j+(T.h x i j)^2))) by
        apply sum_congr rfl;intro i _;exact e i]
  simp only [sum_add_distrib,sum_sub_distrib]
  have H:(∑i:Ix,sign i*(∑j:Ix,sign j*(J.D3 x i i j*T.d x j+(T.h x i j)^2)))=
      (∑i:Ix,sign i*(∑j:Ix,sign j*(J.D3 x i i j*T.d x j)))+HessField T x:=by
    simp only [mul_add,sum_add_distrib]
    unfold HessField hessNorm
    congr 1
    apply sum_congr rfl;intro i _
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  have d:(∑i:Ix,sign i*(Dfield T x*T.h x i i))=Dfield T x*Dfield T x:=by
    calc
      _=∑i:Ix,Dfield T x*(sign i*T.h x i i):=by apply sum_congr rfl;intro i _;ring
      _=_:=by rw [←mul_sum];rfl
  rw [H,C,d]
  ring

theorem div_W(T:Scalar4)(x:Vec):
    divergence (eulerCurrentW T) x=2*Bfield T x+Afield T x*Dfield T x:=by
  unfold divergence cPartial
  simp_rw [(true_W_deriv T x _).deriv]
  unfold Wjet Bfield Afield Dfield mixedHess minkNorm box
  simp [sign,Fin.sum_univ_succ]
  ring

theorem V_gradient(T:Scalar4)(x:Vec):
    (∑i:Ix,T.d x i*eulerCurrentV T x i)=Afield T x*Dfield T x-Bfield T x:=by
  unfold eulerCurrentV Afield Dfield Bfield minkNorm box mixedHess
  simp [sign,Fin.sum_univ_succ]
  ring
theorem W_gradient(T:Scalar4)(x:Vec):
    (∑i:Ix,T.d x i*eulerCurrentW T x i)=(Afield T x)^2:=by
  unfold eulerCurrentW Afield minkNorm
  simp [sign,Fin.sum_univ_succ]
  ring

theorem div_weighted (T:Scalar4)(v:Vec→Vec)(dv:Vec→Vec)(x:Vec)
    (h:∀i,HasDerivAt (fun t=>v (Function.update x i t) i) (dv x i) (x i)):
    divergence (fun y i=>T.field y*v y i) x=
      (∑i:Ix,T.d x i*v x i)+T.field x*divergence v x:=by
  have e(i:Ix):cPartial i (fun y=>T.field y*v y i) x=
      T.d x i*v x i+T.field x*dv x i:=by
    unfold cPartial
    simpa [Function.update_eq_self] using ((T.first x i).fun_mul (h i)).deriv
  have f(i:Ix):cPartial i (fun y=>v y i) x=dv x i:=(h i).deriv
  unfold divergence
  simp_rw [e,f,sum_add_distrib,mul_sum]

theorem div_tauV(T:Scalar4)(J:ThirdJet T)(x:Vec):
    divergence (fun y i=>T.field y*eulerCurrentV T y i) x=
      Afield T x*Dfield T x-Bfield T x+T.field x*((Dfield T x)^2-HessField T x):=by
  rw [div_weighted T (eulerCurrentV T) (Vjet T J) x (true_V_deriv T J x),V_gradient,div_V T J]
theorem div_tauW(T:Scalar4)(x:Vec):
    divergence (fun y i=>T.field y*eulerCurrentW T y i) x=
      (Afield T x)^2+T.field x*(2*Bfield T x+Afield T x*Dfield T x):=by
  rw [div_weighted T (eulerCurrentW T) (Wjet T) x (true_W_deriv T x),W_gradient,div_W]

#print axioms div_V
#print axioms div_W
#print axioms div_tauV
#print axioms div_tauW
end AdS5CFT4.Moduli.CoulombDilaton
