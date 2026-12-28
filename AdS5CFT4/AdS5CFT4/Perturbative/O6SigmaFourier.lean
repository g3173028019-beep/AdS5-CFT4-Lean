import AdS5CFT4.Perturbative.O6SigmaHessian

/-! Actual real sine/cosine fluctuation quadratures of the
two-dimensional sphere Hessian. Their measured derivative
norms and transverse mass contribution produce the diagonal
one longitudinal + four transverse kernel; no spectrum
inserted as an independent input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Finset Matrix

def cosMode(y:V5)(p t x:ℝ)(i:Fin 5):ℝ:=cos (p*t+x)*y i
def sinMode(y:V5)(p t x:ℝ)(i:Fin 5):ℝ:=sin (p*t+x)*y i

theorem cosMode_jet(y:V5)(p t x:ℝ)(i:Fin 5):
    HasDerivAt (fun s=>cosMode y p s x i) (-sin (p*t+x)*p*y i) t:=by
  have H:HasDerivAt (fun s:ℝ=>p*s+x) p t:=by
    simpa using ((hasDerivAt_id t).const_mul p).add_const x
  exact (((hasDerivAt_cos _).comp t H).mul_const (y i))

theorem sinMode_jet(y:V5)(p t x:ℝ)(i:Fin 5):
    HasDerivAt (fun s=>sinMode y p s x i) (cos (p*t+x)*p*y i) t:=by
  have H:HasDerivAt (fun s:ℝ=>p*s+x) p t:=by
    simpa using ((hasDerivAt_id t).const_mul p).add_const x
  exact (((hasDerivAt_sin _).comp t H).mul_const (y i))

theorem pair_kinetic(y:V5)(p t x:ℝ):
    norm5 (fun i=>deriv (fun s=>cosMode y p s x i) t)+
      norm5 (fun i=>deriv (fun s=>sinMode y p s x i) t)=p^2*norm5 y:=by
  have H(i:Fin 5):(-sin (p*t+x)*p*y i)^2+(cos (p*t+x)*p*y i)^2=p^2*(y i)^2:=by
    linear_combination (p*y i)^2*Real.sin_sq_add_cos_sq (p*t+x)
  unfold norm5
  simp_rw [(cosMode_jet y p t x _).deriv,(sinMode_jet y p t x _).deriv]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>H i)

theorem pair_transverse(y:V5)(p t x:ℝ):
    transverse4 (fun i=>cosMode y p t x i)+transverse4 (fun i=>sinMode y p t x i)=
      transverse4 y:=by
  unfold transverse4
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cosMode sinMode
  linear_combination (y i.succ)^2*Real.sin_sq_add_cos_sq (p*t+x)

def fourierGram(p q:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal (fun i=>if i=0 then p else p-q)

theorem actual_matrix_quad(p q:ℝ)(y:V5):
    (∑i:Fin 5,∑j:Fin 5,y i*fourierGram p q i j*y j)=p*norm5 y-q*transverse4 y:=by
  have E(i j:Fin 5):y i*fourierGram p q i j*y j=
      if i=j then (if i=0 then p else p-q)*(y i)^2 else 0:=by
    by_cases H:i=j
    · subst j;simp [fourierGram,Matrix.diagonal_apply];ring
    · simp [fourierGram,Matrix.diagonal_apply,H]
  simp_rw [E]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fin.sum_univ_succ,norm_split]
  simp only [if_pos rfl,ite_true,Fin.succ_ne_zero,if_false,←Finset.mul_sum]
  unfold transverse4
  ring

theorem physical_pair_hessian(y:V5)(pt px k t x:ℝ):
    let phase:=pt*t+px*x
    let Yc:=fun i=>cos phase*y i
    let Ys:=fun i=>sin phase*y i
    let tc:=fun i=>deriv (fun z=>cosMode y pt z (px*x) i) t
    let ts:=fun i=>deriv (fun z=>sinMode y pt z (px*x) i) t
    let xc:=fun i=>deriv (fun z=>cosMode y px z (pt*t) i) x
    let xs:=fun i=>deriv (fun z=>sinMode y px z (pt*t) i) x
    norm5 tc+norm5 ts+norm5 xc+norm5 xs-k^2*(transverse4 Yc+transverse4 Ys)
      =(∑i:Fin 5,∑j:Fin 5,y i*fourierGram (pt^2+px^2) (k^2) i j*y j):=by
  dsimp only
  rw [actual_matrix_quad]
  rw [show norm5 (fun i=>deriv (fun z=>cosMode y pt z (px*x) i) t)+
        norm5 (fun i=>deriv (fun z=>sinMode y pt z (px*x) i) t)=pt^2*norm5 y from pair_kinetic y pt t (px*x)]
  rw [show pt^2*norm5 y+norm5 (fun i=>deriv (fun z=>cosMode y px z (pt*t) i) x)+
       norm5 (fun i=>deriv (fun z=>sinMode y px z (pt*t) i) x)=pt^2*norm5 y+px^2*norm5 y by
       rw [add_assoc,pair_kinetic y px x (pt*t)]]
  have H:=pair_transverse y pt t (px*x)
  unfold cosMode sinMode at H
  rw [H]
  ring

theorem actual_det(p q:ℝ):(fourierGram p q).det=p*(p-q)^4:=by
  unfold fourierGram
  rw [Matrix.det_diagonal,Fin.prod_univ_succ]
  simp

theorem log_ratio {p q:ℝ}(P:0<p)(Q:q<p):
    log ((fourierGram p q).det/(fourierGram p 0).det)=4*log (1-q/p):=by
  rw [actual_det,actual_det,sub_zero]
  have H:p*(p-q)^4/(p*p^4)=(1-q/p)^4:=by
    field_simp [P.ne'] <;>ring
  rw [H,Real.log_pow]
  norm_num

#print axioms physical_pair_hessian
#print axioms actual_det
#print axioms log_ratio
end AdS5CFT4.Perturbative.O6Sigma
