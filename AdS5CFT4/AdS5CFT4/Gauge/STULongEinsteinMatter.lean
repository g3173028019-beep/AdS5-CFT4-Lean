import AdS5CFT4.Gauge.STULongMatterMetric
/-! Original 5D STU trace-reversed source readout after exact
longitudinal Maxwell dualization. All original Ricci components
are retained, including the transverse scale Einstein equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
abbrev Fm:=N→N→ℝ
def z(B x:ℝ):ℝ:=STULongDual.coupling B x
def y(B x:ℝ):ℝ:= (z B x)⁻¹
def normθ(θ:V):ℝ:=STULongDual.norm θ
def g0(j k:N):ℝ:=if j=k then STULongDual.η j else 0
def ff5(B:ℝ)(F0:Fm)(j k:X):ℝ:=∑i:X,inverse B i i*liftF F0 j i*liftF F0 k i
theorem ff5ext(B:ℝ)(F0:Fm)(j k:N):
    ff5 B F0 (ext j) (ext k)=exp (4*B)*STULongDual.ff F0 j k:=by
  fin_cases j <;>fin_cases k <;>
    norm_num [ff5,inverse,liftF,δ,η,w,ext,STULongDual.ff,STULongDual.η,Fin.sum_univ_succ] <;>ring
theorem ff5internal(B:ℝ)(F0:Fm)(j k:X)(hj:3≤j.val):
    ff5 B F0 j k=0:=by unfold ff5 liftF;simp [show ¬j.val<3 by omega]
theorem z_nonzero(B x:ℝ):z B x≠0:=(exp_pos _).ne'
def potential(L B:ℝ)(x:V):ℝ:=∑i:N,U0 L B (x i)
def kinX(dx:N→V)(j k:X):ℝ:=∑i:N,grad (dx i) j*grad (dx i) k/2
def src5(L B:ℝ)(x:V)(dx:N→V)(θ:N→V)(j k:X):ℝ:=
  kinX dx j k+
  (∑i:N,exp (-2*x i)/2*(ff5 B (STULongDual.dualF (z B (x i)) (θ i)) j k-
     metric B j k*F5sq B (STULongDual.dualF (z B (x i)) (θ i))/6))-
  4/(3*L^2)*(∑i:N,exp (-x i))*metric B j k
theorem src5ext(L B:ℝ)(x:V)(dx:N→V)(θ:N→V)(j k:N):
    src5 L B x dx θ (ext j) (ext k)=
      kinX dx (ext j) (ext k)+
        (∑i:N,y B (x i)/2*(θ i j*θ i k-2/3*g0 j k*normθ (θ i)))-
        potential L B x/3*g0 j k:=by
  have G:metric B (ext j) (ext k)=exp (-4*B)*g0 j k:=by
    fin_cases j <;>fin_cases k <;>norm_num [metric,δ,η,w,ext,g0,STULongDual.η]
  have E(i:N):exp (-2*x i)/2*(ff5 B (STULongDual.dualF (z B (x i)) (θ i)) (ext j) (ext k)-
      metric B (ext j) (ext k)*F5sq B (STULongDual.dualF (z B (x i)) (θ i))/6)=
      y B (x i)/2*(θ i j*θ i k-2/3*g0 j k*normθ (θ i)):=by
    rw [G,ff5ext,original_matter_F2,STULongDual.actual_dual_tensor (z_nonzero _ _),
      STULongDual.dual_fsq (z_nonzero _ _)]
    have A:STULongDual.δ j k*STULongDual.η j=g0 j k:=by
      by_cases H:j=k <;>simp [g0,STULongDual.δ,H]
    rw [A]
    unfold y normθ
    have C:exp (-2*x i)*exp (4*B)=z B (x i):=by unfold z STULongDual.coupling;rw [←exp_add];congr 1;ring
    have D:exp (-4*B)*exp (8*B)=exp (4*B):=by rw [←exp_add];congr 1;ring
    calc
      _=exp (-2*x i)*exp (4*B)/(2*z B (x i)^2)*
          (θ i j*θ i k-2/3*g0 j k*STULongDual.norm (θ i)):=by
        rw [show exp (-4*B)*g0 j k*(exp (8*B)*(-2*STULongDual.norm (θ i)/z B (x i)^2))/6=
          exp (4*B)*g0 j k*(-2*STULongDual.norm (θ i)/z B (x i)^2)/6 by
          rw [←D];ring]
        field_simp [z_nonzero B (x i)] <;>ring
      _=_:=by rw [C];field_simp [z_nonzero B (x i)] <;>ring
  unfold src5
  simp_rw [E]
  rw [G]
  unfold potential U0
  have V(i:N):4/L^2*exp (-4*B-x i)=4/L^2*exp (-4*B)*exp (-x i):=by rw [show -4*B-x i=-4*B+ -x i by ring,exp_add];ring
  simp_rw [V,←Finset.mul_sum]
  ring
theorem src5int(L B:ℝ)(x:V)(dx:N→V)(θ:N→V)(j:X)(hj:3≤j.val):
    src5 L B x dx θ j j=
      exp (6*B)*((∑i:N,y B (x i)*normθ (θ i))/6-potential L B x/3):=by
  have G:metric B j j=exp (2*B):=by
    have jn:j≠0:=by intro H;subst j;omega
    simp [metric,δ,η,w,jn,show ¬j.val<3 by omega]
  have E(i:N):exp (-2*x i)/2*(ff5 B (STULongDual.dualF (z B (x i)) (θ i)) j j-
      metric B j j*F5sq B (STULongDual.dualF (z B (x i)) (θ i))/6)=
      exp (6*B)*y B (x i)*normθ (θ i)/6:=by
    rw [ff5internal _ _ _ _ hj,G,original_matter_F2,STULongDual.dual_fsq (z_nonzero _ _)]
    unfold y normθ
    have C:exp (-2*x i)*exp (4*B)=z B (x i):=by unfold z STULongDual.coupling;rw [←exp_add];congr 1;ring
    have D:exp (2*B)*exp (8*B)=exp (6*B)*exp (4*B):=by rw [←exp_add,←exp_add];congr 1;ring
    calc
      _=exp (6*B)*(exp (-2*x i)*exp (4*B))*STULongDual.norm (θ i)/(6*z B (x i)^2):=by
        rw [show exp (2*B)*(exp (8*B)*(-2*STULongDual.norm (θ i)/z B (x i)^2))=
          exp (6*B)*exp (4*B)*(-2*STULongDual.norm (θ i)/z B (x i)^2) by rw [←D];ring]
        field_simp [z_nonzero B (x i)] <;>ring
      _=_:=by rw [C];field_simp [z_nonzero B (x i)] <;>ring
  unfold src5 kinX
  simp_rw [E]
  rw [G]
  have N0:∀i:N,grad (dx i) j=0:=by intro i;simp [grad,show ¬j.val<3 by omega]
  simp_rw [N0,mul_zero,zero_div,Finset.sum_const_zero]
  unfold potential U0
  have R(i:N):exp (6*B)*exp (-4*B-x i)=exp (2*B)*exp (-x i):=by rw [←exp_add,←exp_add];congr 1;ring
  norm_num [Fin.sum_univ_three]
  have A0:=R 0;have A1:=R 1;have A2:=R 2
  calc
    _=exp (6*B)*((y B (x 0)*normθ (θ 0)+y B (x 1)*normθ (θ 1)+y B (x 2)*normθ (θ 2))/6)-
      (4/L^2*(exp (6*B)*exp (-4*B-x 0)+exp (6*B)*exp (-4*B-x 1)+exp (6*B)*exp (-4*B-x 2)))/3:=by
       rw [A0,A1,A2];ring
    _=_:=by ring
#print axioms src5ext
#print axioms src5int
end AdS5CFT4.Gauge.STULong
