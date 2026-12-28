import AdS5CFT4.Perturbative.QuarticAdjointBasis

/-! True finite-color two-exchange Wilson web contractions.
Use the actual traceless generator trace-dual resolution,
not a large-N Casimir substitution. The standard basis
normalization is Tr(T^a T^b)=δ^{ab}/2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.WilsonWeb
open Matrix Finset AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.AdjointBox
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def δ(i j:Fin N):ℂ:=if i=j then 1 else 0

theorem color_kernel (h:0<N)(B:TraceBasis N ι)(i j k l:Fin N):
    ∑a:ι,B.T a i j*B.T a k l=
      δ i l*δ j k/2-δ i j*δ k l/(2*(N:ℂ)):=by
  have H:=congrArg (fun A:M N=>A i j) (basis_resolution h B (unit l k))
  have C:(2:ℂ)*(∑a:ι,B.T a i j*B.T a k l)=
      (∑a:ι,(2*B.T a k l)*B.T a i j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro a _;ring
  simp only [project,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply] at H
  have T:(unit l k).trace=δ k l:=by
    unfold unit δ
    by_cases H:k=l
    · subst l;simp [Matrix.trace_single_eq_same]
    · rw [if_neg H,Matrix.trace_single_eq_of_ne l k (1:ℂ) (Ne.symm H)]
  have Y:(unit l k) i j=δ i l*δ j k:=by
    by_cases H:i=l <;>by_cases J:j=k <;>
      simp [unit,δ,Matrix.single_apply,H,J,eq_comm]
  have O:(1:M N) i j=δ i j:=by rw [Matrix.one_apply];rfl
  rw [T,Y,O] at H
  simp only [unit,Matrix.trace_mul_single,MulOpposite.op_one,one_smul] at H
  rw [←C] at H
  linear_combination -H/2

/-- Literal two-sided insertion of the entire normalized
SU(N) basis into an arbitrary color matrix. -/
theorem sandwich (h:0<N)(B:TraceBasis N ι)(A:M N):
    ∑a:ι,B.T a*A*B.T a=(A.trace/2) • (1:M N)-(1/(2*(N:ℂ))) • A:=by
  apply Matrix.ext;intro i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul]
  calc
    _=∑k:Fin N,∑l:Fin N,A l k*(∑a:ι,B.T a i l*B.T a k j):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a _;ring
    _=∑k:Fin N,∑l:Fin N,A l k*(δ i j*δ l k/2-δ i l*δ k j/(2*(N:ℂ))):=by
      simp_rw [color_kernel h B]
    _=((A.trace/2) • (1:M N)-(1/(2*(N:ℂ))) • A) i j:=by
      have E(k l:Fin N):A l k*(δ i j*δ l k/2-δ i l*δ k j/(2*(N:ℂ)))=
        (if l=k then (δ i j/2)*A l k else 0)-
          (if i=l ∧ k=j then A l k/(2*(N:ℂ)) else 0):=by
        have E1:A l k*(δ i j*δ l k/2)=(if l=k then (δ i j/2)*A l k else 0):=by
          by_cases H:l=k
          · rw [if_pos H,show δ l k=1 by simp [δ,H]];ring
          · rw [if_neg H,show δ l k=0 by simp [δ,H]];ring
        have E2:A l k*(δ i l*δ k j/(2*(N:ℂ)))=(if i=l ∧ k=j then A l k/(2*(N:ℂ)) else 0):=by
          by_cases R:i=l <;>by_cases S:k=j <;>simp [δ,R,S] <;>ring
        rw [mul_sub,E1,E2]
      simp_rw [E,Finset.sum_sub_distrib,ite_and]
      simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.trace,Matrix.diag]
      change (∑k:Fin N, (δ i j/2)*A k k) - A i j/(2*(N:ℂ))=_
      rw [←Finset.mul_sum]
      unfold δ
      ring

def CF(N:ℕ):ℂ:=((N:ℂ)^2-1)/(2*(N:ℂ))
def CA(N:ℕ):ℂ:=N

theorem actual_quadratic (h:0<N)(B:TraceBasis N ι):
    ∑a:ι,B.T a*B.T a=CF N • (1:M N):=by
  have E:=sandwich h B (1:M N)
  simp only [Matrix.mul_one,Matrix.trace_one,Fintype.card_fin] at E
  rw [E,←sub_smul];unfold CF
  congr 1
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne'] <;>ring

theorem noncross_color(h:0<N)(B:TraceBasis N ι):
    (∑a:ι,∑b:ι,(B.T a*B.T b*B.T b*B.T a).trace)/(N:ℂ)=(CF N)^2:=by
  have H:∀a:ι,(∑b:ι,B.T a*B.T b*B.T b*B.T a)=
      B.T a*(∑b:ι,B.T b*B.T b)*B.T a:=by
    intro a
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl;intro b _;simp only [Matrix.mul_assoc]
  have J(a:ι):(∑b:ι,(B.T a*B.T b*B.T b*B.T a).trace)=
      CF N*(B.T a*B.T a).trace:=by
    rw [←Matrix.trace_sum,H,actual_quadratic h B,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul]
  simp_rw [J]
  rw [←Finset.mul_sum,←Matrix.trace_sum,actual_quadratic h B,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne'] <;>ring

theorem actual_cross_insert(h:0<N)(B:TraceBasis N ι)(b:ι):
    (∑a:ι,B.T a*B.T b*B.T a)=(CF N-CA N/2) • B.T b:=by
  rw [sandwich h B,B.traceless b,zero_div,zero_smul,zero_sub,←neg_smul]
  congr 1;unfold CF CA
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne'] <;>ring

theorem crossed_color(h:0<N)(B:TraceBasis N ι):
    (∑a:ι,∑b:ι,(B.T a*B.T b*B.T a*B.T b).trace)/(N:ℂ)=CF N*(CF N-CA N/2):=by
  rw [Finset.sum_comm]
  have H:∀b:ι, (∑a:ι,B.T a*B.T b*B.T a*B.T b)=
      (∑a:ι,B.T a*B.T b*B.T a)*B.T b:=by
    intro b;rw [Matrix.sum_mul]
  have J(b:ι):(∑a:ι,(B.T a*B.T b*B.T a*B.T b).trace)=
      (CF N-CA N/2)*(B.T b*B.T b).trace:=by
    rw [←Matrix.trace_sum,H,actual_cross_insert h B,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  simp_rw [J]
  rw [←Finset.mul_sum,←Matrix.trace_sum,actual_quadratic h B,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne'] <;>ring

#print axioms noncross_color
#print axioms crossed_color
end AdS5CFT4.Perturbative.WilsonWeb
