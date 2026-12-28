import AdS5CFT4.Protected.StressTensorKinematics

/-! # The actual SO(6) 20′ projector in the stress-multiplet scalar exchange
Two null polarization vectors couple to an intermediate symmetric traceless
rank-two tensor through their symmetrized product. Summing the actual
intermediate-index projector yields (σ+τ)/2−1/6 in the 12|34 channel.
The subtracted singlet is not an independent exchanged scalar. -/
noncomputable section
namespace AdS5CFT4.Protected.StressWick
abbrev Tensor := Matrix (Fin 6) (Fin 6) ℂ
def outer (a b:Y) : Tensor:=fun i j=>a i*b j
def project (S:Tensor) : Tensor :=fun i j=>(S i j+S j i)/2-
  (if i=j then S.trace/6 else 0)
def pairT (S T:Tensor) := ∑ i:Fin 6,∑ j:Fin 6,S i j*T i j

theorem symmetric (S:Tensor) (i j:Fin 6):project S i j=project S j i:=by
  by_cases h:i=j <;> simp [project,h,Ne.symm,add_comm]
theorem trace_project (S:Tensor) : (project S).trace=0 := by
  unfold Matrix.trace Matrix.diag;change (∑ i:Fin 6,project S i i)=0
  simp only [project,ite_true,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_add_distrib]
  change (S.trace+S.trace)/2-(∑ _:Fin 6,S.trace)/6=0
  simp <;> ring

theorem fixed_project {S:Tensor} (sy:∀ i j,S i j=S j i) (ht:S.trace=0):project S=S:=by
  ext i j;simp [project,←sy i j,ht] <;> ring

theorem idempotent (S:Tensor) : project (project S)=project S:=fixed_project (symmetric S) (trace_project S)

private lemma prod_outer (a b c e:Y) :
    (∑ i:Fin 6,∑ j:Fin 6,(a i*b j)*(c i*e j))=pol a c*pol b e := by
  unfold pol;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring

lemma frobenius (a b c e:Y) :
    pairT (outer a b) (project (outer c e))=
      (pol a c*pol b e+pol a e*pol b c)/2-pol a b*pol c e/6 := by
  have T:(outer c e).trace=pol c e:=rfl
  have each (i j:Fin 6): outer a b i j*project (outer c e) i j=
      ((a i*b j)*(c i*e j)+(a i*b j)*(e i*c j))/2-
      (if i=j then (a i*b j)*pol c e/6 else 0) := by
    rw [project,T];by_cases h:i=j <;> simp [outer,h] <;> ring
  unfold pairT;simp_rw [each,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_add_distrib]
  rw [prod_outer,prod_outer]
  congr 1
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,←Finset.sum_div,←Finset.sum_mul,pol]

def channelTensor (a b c e:Y) := pol a b*pol c e*pairT (outer a b) (project (outer c e))
theorem R_channel (a b c e:Y) (h:pol a b*pol c e≠0) :
    channelTensor a b c e/(pol a b*pol c e)^2=(sigma a b c e+tau a b c e)/2-1/6 := by
  rw [channelTensor,frobenius,sigma,tau]
  field_simp [left_ne_zero_of_mul h,right_ne_zero_of_mul h] <;> ring

end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.R_channel
