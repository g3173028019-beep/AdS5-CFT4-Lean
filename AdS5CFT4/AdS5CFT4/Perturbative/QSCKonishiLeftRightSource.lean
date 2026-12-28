import AdS5CFT4.Perturbative.QSCKonishiGlobalMixed
import AdS5CFT4.Perturbative.QSCPMuPointwise

/-! Actual left-right symmetric SL(2) source Eq.(40)-(41)
(1504.06640v3 HTML numbering). Its antisymmetric chi
raises P indices, guaranteeing true P_aP^a=0. The
physical m_a+m_partner=1 makes exactly the same chi
map act on the reduced rapidity data. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def chiAction(v:Vec4):Vec4:= ![-v 3,v 2,-v 1,v 0]

theorem chiAction_matrix(v:Vec4):chiAction v=AdS5CFT4.Perturbative.QSC.chi*ᵥv:=by
  funext a
  fin_cases a <;>simp [chiAction,AdS5CFT4.Perturbative.QSC.chi,mulVec,dotProduct,Fin.sum_univ_four]

theorem chiAction_null(v:Vec4):chiAction v⬝ᵥv=0:=by
  simp [chiAction,dotProduct,Fin.sum_univ_four]
  ring

theorem chiAction_even_analytic(p:ℂ→Vec4)(P:EvenAnalytic p):EvenAnalytic (fun w=>chiAction (p w)):=by
  refine ⟨fun w=>congrArg chiAction (P.1 w),?_⟩
  intro a
  fin_cases a
  · exact (P.2 3).neg
  · exact P.2 2
  · exact (P.2 1).neg
  · exact P.2 0

theorem chiAction_upper_diff(p:ℂ→Vec4)(P:UpperDiff p):UpperDiff (fun w=>chiAction (p w)):=by
  intro z Z a
  fin_cases a
  · exact (P z Z 3).neg
  · exact P z Z 2
  · exact (P z Z 1).neg
  · exact P z Z 0

theorem chiAction_physical_chart(p:ℂ→Vec4)(z:ℂ):
    chiAction (physicalPChart p z)=physicalRChart (fun w=>chiAction (p w)) z:=by
  funext a
  fin_cases a <;>norm_num [chiAction,physicalPChart,physicalRChart,kinM,cpow_one] <;>simp

def kinMInt:Fin 4→ℤ:= ![2,1,0,-1]
theorem kinM_as_int(a:Fin 4):kinM a=(kinMInt a:ℂ):=by
  fin_cases a <;>norm_num [kinM,kinMInt]

/-- A fixed (allowed) leading P frame at every d in
the physical charge window, with actual h-dependent
products, not fit spectral values. -/
def kinInputA(d:ℝ):Vec4:= ![1,1,kinProducts d 1,-kinProducts d 0]

theorem kinInputA_products(d:ℝ)(a:Fin 4):
    kinInputA d a*chiAction (kinInputA d) a=kinProducts d a:=by
  fin_cases a <;>simp [kinInputA,chiAction,kinProducts] <;>ring

#print axioms chiAction_matrix
#print axioms chiAction_null
#print axioms chiAction_physical_chart
#print axioms kinInputA_products
end AdS5CFT4.Perturbative.QSC.MixedQ
