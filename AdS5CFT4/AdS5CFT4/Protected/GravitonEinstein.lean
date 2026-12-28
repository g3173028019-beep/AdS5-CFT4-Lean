import AdS5CFT4.Protected.GravitonCurvature
/-! # All components of the AdS₅ Einstein response to two independent BF fields
The equation is linearized Ricci + 4h, with Ricci varied by the original
Palatini connection. The source is the bilinear trace-reversed minimally
coupled stress for mass squared −4, using the two actual scalar derivatives.
There is no helicity projection, no chosen momentum plane, and no assumed
spin-two pole or four-point Ward completion in this calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
def einstein (h:T2) (p:P) (i j:I):=
  (∑ k:I,(d3 (connection h) p k k i j-d3 (connection h) p j k i k))+4*h p i j
def source (a b:P) (p:P) (i j:I):=
  fgrad (fun w=>(VectorExchange.K w a)^2) p i*fgrad (fun w=>(VectorExchange.K w b)^2) p j+
  fgrad (fun w=>(VectorExchange.K w b)^2) p i*fgrad (fun w=>(VectorExchange.K w a)^2) p j-
  (8/3:ℝ)*(VectorExchange.K p a)^2*(VectorExchange.K p b)^2*del i j
lemma delta_contract (d:P) (i:I):(∑ k:I,del k i*d k)=d i:=by simp [del,ite_mul]
lemma contracted {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (i j:I):
    einstein (metric a b) p i j=H a b p*C a b p*
      (3*D a b p i*D a b p j-3*N a b p i*N a b p j+4*del i j):=by
  have A:=NN hz ha hb;have B:=ND hz ha hb;have E:=DD hz ha hb;unfold inner5 at A B E
  unfold einstein;simp_rw [curvTerm hz ha hb,←Finset.mul_sum]
  simp only [ricTerm,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [A,B,E,delta_contract,delta_contract];simp [metric];ring
lemma scalarGrad {p a:P} (hz:0<p 0) (ha:a 0=0) (i:I):
    fgrad (fun w=>(VectorExchange.K w a)^2) p i=2*(VectorExchange.K p a)^2*v p a i:=by
  unfold fgrad dir;rw [((kD hz ha i).fun_pow 2).deriv];simp only [seg0];norm_num;field_simp [hz.ne'] <;> ring
theorem sourced_Einstein {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (ab:Q a b≠0) (i j:I):
    einstein (metric a b) p i j=source a b p i j:=by
  rw [contracted hz ha hb,hc a b p ab];unfold source N D S
  simp_rw [scalarGrad hz ha,scalarGrad hz hb];ring
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.sourced_Einstein
