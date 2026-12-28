import AdS5CFT4.SUSY.FullMixedQuadraticTrace
import AdS5CFT4.SUSY.FullMixedGaussIntertwiner
/-! The finite-color length-two trace dictionary for any
finite marked physical mixed letter set. The original
normal-ordered exact H acts by the actual measured
two-site harmonic matrix with its genuine graded trace
exchange, using the projected color trace metric. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
open GaugeScalarMixed (metric metric_sym true_pair_color)
lemma quadratic_color_read{N:ℕ}(hN:0<N)(r:CPair N):
 (∑s:CPair N,colorDensity r s*metric s.1 s.2)= -2*(N:ℂ)*metric r.1 r.2:=by
 unfold colorDensity
 rw [Fintype.sum_prod_type]
 exact true_pair_color hN r.1 r.2
theorem contract_trace_read{K L N:ℕ}(hN:0<N)(u v z:LPair K L):
 contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2) (traceMode (N:=N) z)=
 (labelRead v z*(-2*(N:ℂ))) • traceMode u:=by
 rw [←color_vertex_read]
 unfold Intertwiner.vertex
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply]
 have T(s:CPair N):pairRemove (v,s) (traceMode (N:=N) z)=
   (labelRead v z*metric s.1 s.2) • vacuum K L N:=by
  rcases s with ⟨p,q⟩;exact read_trace v z p q
 simp_rw [T,map_smul,smul_smul]
 have S(r:CPair N):(∑s:CPair N,(colorDensity r s*(labelRead v z*metric s.1 s.2)) •
    pairCreate (u,r) (vacuum K L N))=
   (labelRead v z*(∑s:CPair N,colorDensity r s*metric s.1 s.2)) • pairCreate (u,r) (vacuum K L N):=by
  rw [Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl;intro s _
  congr 1;ring
 simp_rw [S,quadratic_color_read hN]
 unfold traceMode
 simp only [Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl;intro r _
 congr 1;ring
lemma labels_sum{K L:ℕ}(h:LPair K L→LPair K L→ℂ)(u z:LPair K L):
 (∑v:LPair K L,h u v*labelRead v z)=h u z+koszul z.1 z.2*h u (swapLabels z):=by
 rcases z with ⟨p,q⟩
 unfold labelRead ld swapLabels
 rw [Fintype.sum_prod_type]
 simp only [mul_add,Finset.sum_add_distrib]
 have A:(∑a:Label K L,∑b:Label K L,h u (a,b)*((if a=p then 1 else 0)*(if b=q then 1 else 0)))=h u (p,q):=by
  have T(a b:Label K L):h u (a,b)*((if a=p then 1 else 0)*(if b=q then 1 else 0))=
   if a=p then if b=q then h u (a,b) else 0 else 0:=by
    by_cases A:a=p <;>by_cases B:b=q <;>simp [A,B]
  simp_rw [T]
  have R(a:Label K L):(∑b:Label K L,if a=p then if b=q then h u (a,b) else 0 else 0)=
   if a=p then h u (a,q) else 0:=by
    by_cases T:a=p <;>simp only [T,ite_true,ite_false,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ]
  simp_rw [R]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 have B:(∑a:Label K L,∑b:Label K L,h u (a,b)*(koszul a p*(if a=q then 1 else 0)*(if b=p then 1 else 0)))=
   h u (q,p)*koszul q p:=by
  have T(a b:Label K L):h u (a,b)*(koszul a p*(if a=q then 1 else 0)*(if b=p then 1 else 0))=
   if b=p then (if a=q then h u (a,b)*koszul a p else 0) else 0:=by
    by_cases A:a=q <;>by_cases B:b=p <;>simp [A,B]
  simp_rw [T]
  have R(a:Label K L):(∑b:Label K L,if b=p then (if a=q then h u (a,b)*koszul a p else 0) else 0)=
   if a=q then h u (a,p)*koszul a p else 0:=by
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [R]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 rw [A,B,k_sym q p,mul_comm (h u (q,p))]
theorem actual_quadratic_H{K L N:ℕ}(hN:0<N)(h:LPair K L→LPair K L→ℂ)(z:LPair K L):
 H h (traceMode (N:=N) z)=∑u:LPair K L,(h u z+koszul z.1 z.2*h u (swapLabels z)) • traceMode u:=by
 rw [by_letters]
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,contract_trace_read hN,smul_smul]
 have E(u v:LPair K L):((-1/(2*(N:ℂ)))*h u v)*(labelRead v z*(-2*(N:ℂ)))=h u v*labelRead v z:=by
  have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  field_simp [H] <;>ring
 simp_rw [E,←Finset.sum_smul,labels_sum]
theorem physical_quadratic_H{K L N:ℕ}(hN:0<N)(h:LPair K L→LPair K L→ℂ)(z:LPair K L):
 Hsu h (traceMode (N:=N) z)=∑u:LPair K L,(h u z+koszul z.1 z.2*h u (swapLabels z)) • traceMode u:=by
 rw [actual_SU_source]
 exact actual_quadratic_H hN h z
#print axioms contract_trace_read
#print axioms actual_quadratic_H
#print axioms physical_quadratic_H
end AdS5CFT4.SUSY.FullMixed
