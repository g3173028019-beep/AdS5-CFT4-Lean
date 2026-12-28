import AdS5CFT4.Moduli.D3NullFluxExchange
noncomputable section
namespace AdS5CFT4.Moduli.NullFluxExchange
open Matrix Real Finset
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross matrix)
open scoped Matrix BigOperators
lemma actual_NS_trace(e b f c:Vec):((eta-raised e b-stress e b)*field f c).trace=formPair e b f c:=by
 rw [actual_formPair]
 norm_num [eta,raised,jmat,stress,energy,cross,D3BornInfeld.sq,dot,field,matrix,Matrix.sub_apply,Matrix.mul_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_four] <;>ring
theorem actual_NS_source(T:ℝ)(e b f c:Vec)(he:D3BornInfeld.sq e=D3BornInfeld.sq b)(hp:dot e b=0):
 HasDerivAt (sourceDBI T e b (field f c)) (-T/2*formPair e b f c) 0:=by
 rw [←actual_NS_trace];exact actual_source_jet T e b he hp (field f c)
#print axioms actual_NS_source
end AdS5CFT4.Moduli.NullFluxExchange
