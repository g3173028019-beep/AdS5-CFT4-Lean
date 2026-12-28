import AdS5CFT4.SUSY.FullMixedFlavorColorWard
/-! Exact finite species reindexing turns the four original
operator-leg insertions into the true output-minus-input
variation of the marked two-singleton density. This holds
with an odd one-body generator because its two-site action
includes the graded second-site phase. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

private lemma replace_first_sum {A W:Type*} [Fintype A] [DecidableEq A] [AddCommGroup W] [Module ℂ W]
    (f:A×A→ℂ) (g:A×A→W) (a b:A) :
    (∑u:A×A,f u • (if b=u.1 then g (a,u.2) else 0))=
      ∑u:A×A,(if a=u.1 then f (b,u.2) else 0) • g u := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i j=>(if a=i then f (b,j) else 0) • g (i,j))]
  simp [smul_ite,ite_smul]

private lemma replace_second_sum {A W:Type*} [Fintype A] [DecidableEq A] [AddCommGroup W] [Module ℂ W]
    (f:A×A→ℂ) (g:A×A→W) (s:A→ℂ) (a b:A) :
    (∑u:A×A,f u • (s u.1 • (if b=u.2 then g (u.1,a) else 0)))=
      ∑u:A×A,(if a=u.2 then s u.1*f (u.1,b) else 0) • g u := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [smul_ite,ite_smul,smul_smul,mul_comm]

def densityVariation {K L:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) (u v:LPair K L) : ℂ :=
  (if a=u.1 then h (b,u.2) v else 0)+
  (if a=u.2 then legSign a b u.1*h (u.1,b) v else 0)-
  (if b=v.2 then legSign a b v.1*h u (v.1,a) else 0)-
  (if b=v.1 then h u (a,v.2) else 0)

theorem actual_species_reindex {K L N:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) :
    (∑u:LPair K L,∑v:LPair K L,h u v • vertexVariation (N:=N) a b u v)=
      ∑u:LPair K L,∑v:LPair K L,densityVariation a b h u v • flavorVertex u v := by
  have A : (∑u:LPair K L,∑v:LPair K L,h u v • (if b=u.1 then flavorVertex (N:=N) (a,u.2) v else 0))=
      ∑u:LPair K L,∑v:LPair K L,(if a=u.1 then h (b,u.2) v else 0) • flavorVertex u v := by
    rw [sum_comm]
    conv_rhs=>rw [sum_comm]
    apply sum_congr rfl
    intro v _
    exact replace_first_sum (fun u=>h u v) (fun u=>flavorVertex (N:=N) u v) a b
  have B : (∑u:LPair K L,∑v:LPair K L,h u v • (legSign a b u.1 •
      (if b=u.2 then flavorVertex (N:=N) (u.1,a) v else 0)))=
      ∑u:LPair K L,∑v:LPair K L,(if a=u.2 then legSign a b u.1*h (u.1,b) v else 0) • flavorVertex u v := by
    rw [sum_comm]
    conv_rhs=>rw [sum_comm]
    apply sum_congr rfl
    intro v _
    exact replace_second_sum (fun u=>h u v) (fun u=>flavorVertex (N:=N) u v) (legSign a b) a b
  have C : (∑u:LPair K L,∑v:LPair K L,h u v • (legSign a b v.1 •
      (if v.2=a then flavorVertex (N:=N) u (v.1,b) else 0)))=
      ∑u:LPair K L,∑v:LPair K L,(if b=v.2 then legSign a b v.1*h u (v.1,a) else 0) • flavorVertex u v := by
    apply sum_congr rfl
    intro u _
    simpa only [@eq_comm _ a] using replace_second_sum (h u) (flavorVertex (N:=N) u) (legSign a b) b a
  have D : (∑u:LPair K L,∑v:LPair K L,h u v • (if v.1=a then flavorVertex (N:=N) u (b,v.2) else 0))=
      ∑u:LPair K L,∑v:LPair K L,(if b=v.1 then h u (a,v.2) else 0) • flavorVertex u v := by
    apply sum_congr rfl
    intro u _
    simpa only [@eq_comm _ a] using replace_first_sum (h u) (flavorVertex (N:=N) u) b a
  apply LinearMap.ext
  intro w
  have A':=LinearMap.congr_fun A w
  have B':=LinearMap.congr_fun B w
  have C':=LinearMap.congr_fun C w
  have D':=LinearMap.congr_fun D w
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,op_ite_read] at A' B' C' D'
  simp only [vertexVariation,densityVariation,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,op_ite_read,smul_add,smul_sub,add_smul,sub_smul,
    sum_add_distrib,sum_sub_distrib,A',B',C',D']

theorem actual_flavor_H_covariance {K L N:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) (P:spinEven h) :
    comm (flavorE (N:=N) a b) (H h)=H (densityVariation a b h) := by
  rw [actual_H_vertexWard h P,actual_species_reindex,actual_H_letter_sum]

#print axioms actual_species_reindex
#print axioms actual_flavor_H_covariance
end AdS5CFT4.SUSY.FullMixed
