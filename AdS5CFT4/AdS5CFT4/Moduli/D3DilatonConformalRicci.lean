import AdS5CFT4.Moduli.D3DilatonConformalConnection
/-! All actual conformal Lorentz Ricci slots and the compensator
scalar curvature. The other independent local κ invariant in the
flat WZ EFT is the true √|ĝ| R(ĝ)² combination; the leading
free radial wave kills it pointwise. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Real Finset
open scoped BigOperators

theorem trace_connection(v:Vec)(p:Ix):(∑k:Ix,algebraΓ v k k p)=4*v p:=by
  fin_cases p <;>norm_num [algebraΓ,δ,flat,sign,Fin.sum_univ_succ] <;>ring

theorem trace_dfirst(H:Mat)(s:∀i j,H i j=H j i)(i j:Ix):
    (∑k:Ix,algebraD H k k i j)=2*H i j-flat i j*box H:=by
  have e:H j i=H i j:=s j i
  unfold algebraD box
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [show (∑k:Ix,δ k i*H k j)=H i j by simp [δ,ite_mul],
    show (∑k:Ix,δ k j*H k i)=H j i by simp [δ,ite_mul],e]
  have q:(∑k:Ix,flat i j*sign k*H k k)=flat i j*∑k:Ix,sign k*H k k:=by
    rw [mul_sum];apply sum_congr rfl;intro k _;ring
  rw [q];ring

theorem trace_dsecond(H:Mat)(s:∀i j,H i j=H j i)(i j:Ix):
    (∑k:Ix,algebraD H j k i k)=4*H i j:=by
  have e:(∑k:Ix,algebraD H j k i k)=∑k:Ix,algebraΓ (H j) k k i:=by
    apply sum_congr rfl;intro k _
    unfold algebraD algebraΓ
    have h:flat i k=flat k i:=by
      by_cases e:i=k
      · subst k;rfl
      · simp [flat,δ,e,Ne.symm e]
    rw [h]
    ring
  rw [e,trace_connection,s j i]

theorem quadratic_trace1(v:Vec)(i j:Ix):
    (∑k:Ix,∑p:Ix,algebraΓ v k k p*algebraΓ v p i j)=
      4*(2*v i*v j-flat i j*minkNorm v):=by
  rw [sum_comm]
  simp_rw [←sum_mul,trace_connection]
  fin_cases i <;>fin_cases j <;>norm_num [algebraΓ,δ,flat,sign,minkNorm,Fin.sum_univ_succ] <;>ring

theorem quadratic_trace2(v:Vec)(i j:Ix):
    (∑k:Ix,∑p:Ix,algebraΓ v k j p*algebraΓ v p i k)=
      6*v i*v j-2*flat i j*minkNorm v:=by
  fin_cases i <;>fin_cases j <;>norm_num [algebraΓ,δ,flat,sign,minkNorm,Fin.sum_univ_succ] <;>ring

def actualRicci(u:Scalar4)(x:Vec)(i j:Ix):ℝ:=
    (∑k:Ix,(cPartial k (fun y=>conn u y k i j) x-cPartial j (fun y=>conn u y k i k) x))+
    (∑k:Ix,∑p:Ix,(conn u x k k p*conn u x p i j-conn u x k j p*conn u x p i k))

theorem true_conformal_Ricci(u:Scalar4)(x:Vec)(i j:Ix):
    actualRicci u x i j= -2*u.h x i j-flat i j*box (u.h x)+
      2*(u.d x i*u.d x j-flat i j*minkNorm (u.d x)):=by
  unfold actualRicci
  simp_rw [actual_connection_derivative,actual_connection,sum_sub_distrib]
  rw [trace_dfirst _ (u.sym x),trace_dsecond _ (u.sym x),quadratic_trace1,quadratic_trace2]
  ring

def actualR(u:Scalar4)(x:Vec):ℝ:=∑i:Ix,∑j:Ix,confInverse u x i j*actualRicci u x i j
theorem true_scalar_curvature(u:Scalar4)(x:Vec):
    actualR u x= -6*exp (-2*u.field x)*(box (u.h x)+minkNorm (u.d x)):=by
  unfold actualR
  simp_rw [true_conformal_Ricci,confInverse]
  simp [flat,δ,sign,box,minkNorm,Fin.sum_univ_succ]
  ring

def scalarScale(c:ℝ)(T:Scalar4):Scalar4 where
  field x:=c*T.field x
  d x i:=c*T.d x i
  h x i j:=c*T.h x i j
  first x i:=(T.first x i).const_mul c
  second x i j:=(T.second x i j).const_mul c
  sym x i j:=by rw [T.sym x i j]

theorem actual_compensator_R(T:Scalar4)(x:Vec):
    actualR (scalarScale (-1) T) x=
      6*exp (2*T.field x)*(box (T.h x)-minkNorm (T.d x)):=by
  rw [true_scalar_curvature]
  change -6*exp (-2*(-1*T.field x))*
    (box (fun i j=> -1*T.h x i j)+minkNorm (fun i=> -1*T.d x i))=_
  have h:box (fun i j=> -1*T.h x i j)= -box (T.h x):=by unfold box;simp [sum_neg_distrib,mul_neg]
  rw [h,mink_scale,show -2*(-1*T.field x)=2*T.field x by ring]
  ring

theorem actual_on_shell_R {f:ℝ}(fp:0<f)(T:Scalar4)(x:Vec)
    (shell:box ((radialScalar f T).h x)=0):actualR (scalarScale (-1) T) x=0:=by
  rw [actual_compensator_R,(on_shell_compensator f fp T x).mp shell,sub_self,mul_zero]

#print axioms true_conformal_Ricci
#print axioms true_scalar_curvature
#print axioms actual_on_shell_R
end AdS5CFT4.Moduli.CoulombDilaton
