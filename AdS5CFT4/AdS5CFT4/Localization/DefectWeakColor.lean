import AdS5CFT4.Perturbative.CuspColor
/-! Finite-rank ordered Wilson-line tree four-scalar contraction.
Use genuine traceless covariance from the measured inverse trace
pairing, not just a planar color-ordered rule. ζ=0 for U(N),
ζ=1/N for SU(N). Four external scalar free propagators (and
path-ordered fundamental insertion) are physical perturbative input. -/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.DefectWeak
open AdS5CFT4.Perturbative.NullCusp

def col {N:ℕ}(ζ:ℝ)(i j k l:Fin N):ℝ:=(kδ i l*kδ j k-ζ*kδ i j*kδ k l)/2
theorem su_col {N:ℕ}(i j k l:Fin N):col (1/(N:ℝ)) i j k l=cov i j k l:=by unfold col cov;ring
def cas(N:ℕ)(ζ:ℝ):ℝ:=((N:ℝ)-ζ)/2
theorem paired {N:ℕ}(ζ:ℝ)(i k:Fin N):
    (∑j:Fin N,col ζ i j j k)=cas N ζ*kδ i k:=by
  unfold col cas kδ
  by_cases K:i=k
  · subst k
    simp only [if_true,one_mul]
    have E(j:Fin N):ζ*(if i=j then (1:ℝ) else 0)*(if j=i then 1 else 0)=if i=j then ζ else 0:=by
      by_cases J:i=j
      · subst j;simp
      · simp [J,Ne.symm J]
    simp_rw [E]
    rw [←sum_div,sum_sub_distrib]
    simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  · have E(j:Fin N):ζ*(if i=j then (1:ℝ) else 0)*(if j=k then 1 else 0)=0:=by
      by_cases J:i=j
      · subst j;simp [K]
      · simp [J]
    simp only [K,if_false,zero_mul,one_mul,E,sub_zero,zero_div,sum_const_zero,mul_zero]
theorem paired_rev {N:ℕ}(ζ:ℝ)(j l:Fin N):
    (∑i:Fin N,col ζ i j l i)=cas N ζ*kδ j l:=by
  have E(i:Fin N):col ζ i j l i=col ζ j i i l:=by
    unfold col kδ
    by_cases H:i=l
    · subst l;by_cases K:i=j
      · subst j;simp
      · simp [K,Ne.symm K]
    · by_cases K:i=j
      · subst j;simp [H,Ne.symm H]
      · simp [H,K,Ne.symm H,Ne.symm K]
  simp_rw [E]
  exact paired ζ j l

def adjacent {N:ℕ}(ζ:ℝ):ℝ:=
  (∑i:Fin N,∑k:Fin N,∑j:Fin N,∑l:Fin N,col ζ i j j k*col ζ k l l i)/(N:ℝ)
def nested {N:ℕ}(ζ:ℝ):ℝ:=
  (∑j:Fin N,∑l:Fin N,∑i:Fin N,∑k:Fin N,col ζ i j l i*col ζ j k k l)/(N:ℝ)
def crossed {N:ℕ}(ζ:ℝ):ℝ:=
  (∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,col ζ i j k l*col ζ j k l i)/(N:ℝ)
theorem adjacent_eval {N:ℕ}(H:0<N)(ζ:ℝ):adjacent (N:=N) ζ=(cas N ζ)^2:=by
  unfold adjacent
  simp_rw [←mul_sum,paired,←sum_mul,paired]
  have E(i k:Fin N):(cas N ζ*kδ i k)*(cas N ζ*kδ k i)=if i=k then (cas N ζ)^2 else 0:=by
    by_cases K:i=k
    · subst k;simp [kδ,pow_two]
    · simp [kδ,K,Ne.symm K]
  simp_rw [E]
  simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne']
theorem nested_eval {N:ℕ}(H:0<N)(ζ:ℝ):nested (N:=N) ζ=(cas N ζ)^2:=by
  unfold nested
  simp_rw [←mul_sum,paired,←sum_mul,paired_rev]
  have E(j l:Fin N):(cas N ζ*kδ j l)*(cas N ζ*kδ j l)=if j=l then (cas N ζ)^2 else 0:=by
    by_cases K:j=l <;>simp [kδ,K,pow_two]
  simp_rw [E]
  simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne']
theorem cross_term {N:ℕ}(ζ:ℝ)(i j k l:Fin N):
    col ζ i j k l*col ζ j k l i=
    ((if l=i then if k=i then if j=i then 1+ζ^2 else 0 else 0 else 0)-
      ζ*((if l=i then if k=j then 1 else 0 else 0)+(if l=k then if j=i then 1 else 0 else 0)))/4:=by
  unfold col kδ
  split_ifs <;> subst_vars <;> simp_all <;>ring

theorem crossed_eval {N:ℕ}(H:0<N)(ζ:ℝ):crossed (N:=N) ζ=(1-2*ζ*N+ζ^2)/4:=by
  unfold crossed
  simp_rw [cross_term,←sum_div,sum_sub_distrib,←mul_sum]
  have A(i j k:Fin N):(∑l:Fin N,if l=i then if k=i then if j=i then (1:ℝ)+ζ^2 else 0 else 0 else 0)=
      if k=i then if j=i then 1+ζ^2 else 0 else 0:=by simp
  have B(i j k:Fin N):(∑l:Fin N,if l=i then if k=j then (1:ℝ) else 0 else 0)=if k=j then 1 else 0:=by simp
  have CC (i j k:Fin N):(∑l:Fin N,if l=k then if j=i then (1:ℝ) else 0 else 0)=if j=i then 1 else 0:=by simp
  simp only [sum_add_distrib,A,B,CC]
  simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne']
  ring

theorem su_ratio {N:ℕ}(H:1<N):
    crossed (N:=N) (1/N)/adjacent (N:=N) (1/N) = -1/((N:ℝ)^2-1):=by
  rw [crossed_eval (by omega),adjacent_eval (by omega)];unfold cas
  have Q:(1:ℝ)<N:=by exact_mod_cast H
  have R:(N:ℝ)^2-1≠0:=by nlinarith
  field_simp [show (N:ℝ)≠0 by positivity,R]
  ring
theorem u_ratio{N:ℕ}(H:0<N):
    crossed (N:=N) 0/adjacent (N:=N) 0=1/(N:ℝ)^2:=by
  rw [crossed_eval H,adjacent_eval H];unfold cas
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne']
  ring

#print axioms adjacent_eval
#print axioms nested_eval
#print axioms crossed_eval
#print axioms su_ratio
end AdS5CFT4.Localization.DefectWeak
