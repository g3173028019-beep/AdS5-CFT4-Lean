import AdS5CFT4.Localization.InverseGapHarmonic
import AdS5CFT4.Localization.InverseGapRegularAE
/-! # Exact inverse-square gap expectation of the true finite-rank Gaussian
Use the original polynomial Gaussian Stein identity: the true
Vandermonde gradient Dirichlet norm is its homogeneity degree times
its actual square norm, because the Vandermonde Laplacian vanishes.
The already verified cyclic cancellation identifies that gradient
norm with the weighted inverse-square gap sum on the regular locus.
-/
noncomputable section
open Real MeasureTheory MvPolynomial Finset
namespace AdS5CFT4.Localization.InverseGap
open MatrixStein

theorem pair_linear{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)(i j:Fin N):
    x i*r x i j+x j*r x j i=if i=j then 0 else 1:=by
  by_cases E:i=j
  · subst j;simp
  · have G:x i-x j≠0:=sub_ne_zero.mpr (fun P↦E (H P))
    have G':x j-x i≠0:=sub_ne_zero.mpr (fun P↦E (H P.symm))
    rw [if_neg E]
    unfold r
    field_simp [G,G'] <;>ring

theorem score_linear{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    ∑i:Fin N,x i*b x i=(N:ℝ)*((N:ℝ)-1)/2:=by
  unfold b
  simp_rw [mul_sum]
  let S:=∑i:Fin N,∑j:Fin N,x i*r x i j
  have M:(∑i:Fin N,∑j:Fin N,x j*r x j i)=S:=sum_comm
  have E:(∑i:Fin N,∑j:Fin N,(x i*r x i j+x j*r x j i))=2*S:=by
    simp only [sum_add_distrib,M]
    change S+S=2*S
    ring
  have F:(∑i:Fin N,∑j:Fin N,if i=j then (0:ℝ) else 1)=(N:ℝ)*((N:ℝ)-1):=by
    have E(i j:Fin N):(if i=j then (0:ℝ) else 1)=1-(if i=j then 1 else 0):=by split <;>norm_num
    simp_rw [E,sum_sub_distrib]
    simp <;>ring
  simp_rw [pair_linear H] at E
  rw [F] at E
  change S=_
  linarith

def Xpoly(N:ℕ):Poly N:=∑i:Fin N,X i*(delta N*pderiv i (delta N))
def Rpoly(N:ℕ):Poly N:=∑i:Fin N,pderiv i (delta N*pderiv i (delta N))

theorem avg_univ{N:ℕ}{ι:Type*}[Fintype ι](f:ι→Poly N):
    avg (∑i,f i)=∑i,avg (f i):=by
  unfold avg
  simp_rw [map_sum]
  exact integral_finsetSum _ (fun i _↦integrableP (f i))

theorem stein_energy(N:ℕ):avg (Xpoly N)=avg (Rpoly N):=by
  unfold Xpoly Rpoly
  rw [avg_univ,avg_univ]
  apply sum_congr rfl
  intro i _
  exact stein i _

theorem X_eval{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    eval x (Xpoly N)=weylWeight x*((N:ℝ)*((N:ℝ)-1)/2):=by
  unfold Xpoly
  simp only [map_sum,map_mul,eval_X,grad_actual H]
  have E:(∑i:Fin N,x i*(eval x (delta N)*(eval x (delta N)*b x i)))=
      (eval x (delta N))^2*(∑i:Fin N,x i*b x i):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [E,score_linear H,←map_pow]
  change eval x (z N)*_=_
  rw [z_eval]

theorem R_eval{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    eval x (Rpoly N)=weylWeight x*∑i:Fin N,h x i:=by
  unfold Rpoly
  simp only [pderiv_mul,map_sum,map_add,map_mul,sum_add_distrib,←pow_two]
  rw [←mul_sum,lap_zero H,mul_zero,add_zero]
  simp_rw [map_pow]
  exact grad_squares H

theorem weight_int(N:ℕ):(∫x:cartan N,weylWeight x ∂gaussianCartan N)=partition N:=by
  have A:=W_one N
  unfold W at A
  rw [mul_one] at A
  have B:avg (z N)=partition N:=by
    simpa using (div_eq_iff (partition_pos N).ne').mp A
  simpa only [avg,z_eval] using B

theorem weighted_inverse_integrable(N:ℕ):Integrable (fun x:cartan N↦weylWeight x*∑i:Fin N,h x i) (gaussianCartan N):=by
  exact (integrableP (Rpoly N)).congr ((regular_ae N).mono (fun x H↦R_eval H))

theorem inverse_expectation(N:ℕ):
    (∫x:cartan N,weylWeight x*∑i:Fin N,h x i ∂gaussianCartan N)=
      partition N*((N:ℝ)*((N:ℝ)-1)/2):=by
  have A:avg (Xpoly N)=(∫x:cartan N,weylWeight x*((N:ℝ)*((N:ℝ)-1)/2) ∂gaussianCartan N):=
    integral_congr_ae ((regular_ae N).mono (fun x H↦X_eval H))
  have B:avg (Rpoly N)=(∫x:cartan N,weylWeight x*∑i:Fin N,h x i ∂gaussianCartan N):=
    integral_congr_ae ((regular_ae N).mono (fun x H↦R_eval H))
  rw [integral_mul_const,weight_int] at A
  rw [←B,←stein_energy,A]
#print axioms weighted_inverse_integrable
#print axioms inverse_expectation
end AdS5CFT4.Localization.InverseGap
