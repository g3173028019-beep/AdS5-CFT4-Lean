import AdS5CFT4.Gauge.BackgroundDiracOperator
set_option maxHeartbeats 500000
/-! Derive the actual background Lichnerowicz gauge term by symmetrizing the
true squared Dirac operator. The factor 1/2 is not inserted as an independent
spin energy assumption. Pure gauge background in flat Euclidean 4d. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.SUSY.SchurKK
variable {N:ℕ}
theorem spin_subSection(M:Mat)(ψ ξ:Spinor N):spinAct M (ψ-ξ)=spinAct M ψ-spinAct M ξ:=by
  funext a;simp only [spinAct,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
theorem spin_zero (ψ:Spinor N):spinAct 0 ψ=0:=by
  funext a;simp [spinAct]
theorem spin_two_identity(ψ:Spinor N):spinAct ((2:ℂ) • (1:Mat)) ψ=2 • ψ:=by
  rw [show (2:ℂ) • (1:Mat)=1+1 by rw [two_smul],spin_add,spin_one,two_smul]
theorem sym_pair (B:Connection N Smooth)(ψ:Spinor N)(i j:V):
    spinAct (g i*g j) (dcov B i (dcov B j ψ))+spinAct (g j*g i) (dcov B i (dcov B j ψ))=
      if i=j then 2 • dcov B i (dcov B i ψ) else 0:=by
  rw [←spin_add,g_cliff]
  by_cases h:i=j
  · subst j;simp only [δ,ite_true,mul_one,spin_two_identity]
  · simp only [δ,if_neg h,mul_zero,zero_smul,spin_zero]

def lap(B:Connection N Smooth)(ψ:Spinor N):Spinor N:=∑i:V,dcov B i (dcov B i ψ)
def spinCurv2(B:Connection N Smooth)(ψ:Spinor N):Spinor N:=
    ∑i:V,∑j:V,spinAct (g i*g j) (fun s=>bracket (curv continuum B i j) (ψ s))
theorem actual_lichnerowicz(B:Connection N Smooth)(ψ:Spinor N):
    2 • dirac B (dirac B ψ)=2 • lap B ψ+spinCurv2 B ψ:=by
  let P:=∑i:V,∑j:V,spinAct (g i*g j) (dcov B i (dcov B j ψ))
  let Q:=∑i:V,∑j:V,spinAct (g j*g i) (dcov B i (dcov B j ψ))
  have E:P+Q=2 • lap B ψ:=by
    unfold P Q lap
    simp_rw [←Finset.sum_add_distrib,sym_pair]
    simp [Finset.smul_sum]
  have C:spinCurv2 B ψ=P-Q:=by
    have R(i j:V):spinAct (g i*g j) (fun s=>bracket (curv continuum B i j) (ψ s))=
      spinAct (g i*g j) (dcov B i (dcov B j ψ))-spinAct (g i*g j) (dcov B j (dcov B i ψ)):=by
      rw [←actual_commutator B ψ i j,spin_subSection]
    unfold spinCurv2 P Q
    simp_rw [R,Finset.sum_sub_distrib]
    have H:(∑i:V,∑j:V,spinAct (g i*g j) (dcov B j (dcov B i ψ)))=
      (∑i:V,∑j:V,spinAct (g j*g i) (dcov B i (dcov B j ψ))):=Finset.sum_comm
    rw [H]
  rw [C,actual_dirac_square]
  change 2 • P=2 • lap B ψ+(P-Q)
  rw [←E];abel
#print axioms actual_lichnerowicz
end AdS5CFT4.Gauge.Background
