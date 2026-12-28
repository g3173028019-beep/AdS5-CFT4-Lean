import AdS5CFT4.Protected.GravitonEinstein
/-! # The second physical vertex in all five Einstein directions
The probe-leg pair now contributes its actual conserved minimally coupled
stress, including both derivative contractions *and* the scalar mass term.
The trace part must not be dropped as it would be for a TT-only test. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
def legG (a:P) (p:P) (i:I):=fgrad (fun w=>(VectorExchange.K w a)^2) p i
def lagPair (a b p:P):=inner5 (legG a p) (legG b p)-4*(S a b p)^2
def matter (a b p:P) (i j:I):=legG a p i*legG b p j+legG b p i*legG a p j-del i j*lagPair a b p
def vtx (a b c e p:P):=∑ i:I,∑ j:I,metric b e p i j*matter a c p i j
def mark (a b p:P):=Q a b*S a b p
private lemma dotGrad (d:P) {p a:P} (hz:0<p 0) (ha:a 0=0):
    inner5 d (legG a p)=2*(VectorExchange.K p a)^2*inner5 d (v p a):=by
  unfold inner5 legG;simp_rw [scalarGrad hz ha];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro;intro;ring
lemma lag_resolved {p a c:P} (hz:0<p 0) (ha:a 0=0) (hc:c 0=0):
    lagPair a c p= -8*(S a c p)^2*mark a c p:=by
  rw [lagPair,dotGrad _ hz hc,dot_comm,dotGrad _ hz ha,dot_comm,gradient_dot hz ha hc];unfold mark S;ring
lemma D_dot {p a b c:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (hc:c 0=0):
  inner5 (D a b p) (v p c)=2*(mark b c p-mark a c p):=by
  change (∑ i:I,(v p a i-v p b i)*v p c i)=_;simp only [sub_mul,Finset.sum_sub_distrib]
  change inner5 (v p a) (v p c)-inner5 (v p b) (v p c)=_
  rw [gradient_dot hz ha hc,gradient_dot hz hb hc];unfold mark S;ring
private lemma traceDot (d:P):
    (∑ i:I,∑ j:I,del j i*d j*d i)=inner5 d d:=by simp_rw [←Finset.sum_mul,delta_contract];rfl
theorem vertex_contraction (a b c e p:P):vtx a b c e p=H b e p*
    (2*inner5 (D b e p) (legG a p)*inner5 (D b e p) (legG c p)-lagPair a c p*inner5 (D b e p) (D b e p)):=by
  let d:=D b e p
  have E (i j:I):metric b e p i j*matter a c p i j=H b e p*(
    (d i*legG a p i)*(d j*legG c p j)+(d i*legG c p i)*(d j*legG a p j)-lagPair a c p*(del j i*d j*d i)):=by
    unfold metric matter d;rw [del_symm j i];ring
  unfold vtx;simp_rw [E,←Finset.mul_sum];simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [traceDot];simp only [←Finset.sum_mul,inner5,d];ring
theorem actual_second_vertex {p a b c e:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (hc:c 0=0) (he:e 0=0):
    vtx a b c e p= -32/(3*Q b e)*((S a c p)^2*S b e p)*
      ((mark e a p-mark b a p)*(mark e c p-mark b c p)+mark b e p*mark a c p):=by
  rw [vertex_contraction,dotGrad _ hz ha,dotGrad _ hz hc,D_dot hz hb he ha,D_dot hz hb he hc,
    DD hz hb he,lag_resolved hz ha hc];unfold C H mark S;ring
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.actual_second_vertex
