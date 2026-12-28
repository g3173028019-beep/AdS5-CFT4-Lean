import AdS5CFT4.Protected.MixedTensorExchangeForm
import AdS5CFT4.Protected.GravitonEinstein
/-! Full trace-reversed Fierz–Pauli tensor equation, with the
mass and trace terms of the independent reduced IIB action. The
literal Palatini connection is traced in all five coordinates.
The explicit mixed inverse is not a TT pole model or a numerical
solution: each Einstein component agrees with the source. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.MixedTensor
open Real Filter VectorExchange
def coeff8(n:ℕ):ℝ:=(pval n+1)*(pval n+2)/8
def ricTerm(n:ℕ)(v d:P)(i j k:I):ℝ:=
 -coeff8 n*(d i*d j)*(v k*v k)+coeff8 n*(d i*v j+d j*v i)*(v k*d k)+
 ((pval n+2)/2*del i j-coeff8 n*(v i*v j))*(d k*d k)-
 (pval n+2)/2*d j*(del k i*d k)-pval n/2*d i*(del k j*d k)+pval n/2*d i*d j
set_option maxHeartbeats 500000 in
lemma curvature_term(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(i j k:I):
 d3 (connection (metric n a b)) x k k i j-d3 (connection (metric n a b)) x j k i k=
 hscale n a b x*ricTerm n (N a b x) (D a b x) i j k:=by
 have XE (q i j k:I):=triD _ _ _ _ x q i j k (hreg n hz ha hb q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)
 have YE (q i j k:I):=triD _ _ _ _ x q i j k (hreg n hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k)
 have ZE (q i j k:I):=triD _ _ _ _ x q i j k (hreg n hz ha hb q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
 have TE (q i j k:I):=triD _ _ _ _ x q i j k (hreg n hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
 simp_rw [genuine_gamma n hz ha hb,gamma_derivative n hz ha hb,XE,YE,ZE,TE,hgrad n hz ha hb,dN hz ha hb,dD hz ha hb,del_self]
 unfold ricTerm coeff8
 rw [del_symm j k,del_symm j i]
 ring
def trace(n:ℕ)(a b x:P):ℝ:=∑ i:I,metric n a b x i i
def mass(n:ℕ):ℝ:=(pval n)^2-4
def FP(n:ℕ)(a b x:P)(i j:I):ℝ:=
 einstein (metric n a b) x i j+mass n/2*(metric n a b x i j+trace n a b x/3*del i j)
lemma actual_trace(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0):trace n a b x=hscale n a b x*(2*C a b x):=by
 unfold trace metric
 simp_rw [mul_assoc,←Finset.mul_sum]
 change hscale n a b x*inner5 (D a b x) (D a b x)=_
 rw [DD hz ha hb]
lemma contracted(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 FP n a b x i j=hscale n a b x*C a b x*((pval n+1)*(pval n+2)/12)*
 (3*D a b x i*D a b x j-3*N a b x i*N a b x j+4*del i j):=by
 rw [FP,actual_trace n hz ha hb]
 unfold einstein
 simp_rw [curvature_term n hz ha hb,←Finset.mul_sum]
 unfold ricTerm
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
 simp only [←Finset.mul_sum]
 have A:(∑ k:I,N a b x k*N a b x k)=4-2*C a b x:=NN hz ha hb
 have B:(∑ k:I,N a b x k*D a b x k)=0:=ND hz ha hb
 have C':(∑ k:I,D a b x k*D a b x k)=2*C a b x:=DD hz ha hb
 rw [A,B,C',delta_contract,delta_contract]
 simp only [metric,mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 unfold coeff8
 ring
def physicalSource(n:ℕ)(a b x:P)(i j:I):ℝ:=
 fgrad (fun w=>(VectorExchange.K w a)^2) x i*fgrad (fun w=>(VectorExchange.K w b)^(n+2)) x j+
 fgrad (fun w=>(VectorExchange.K w b)^(n+2)) x i*fgrad (fun w=>(VectorExchange.K w a)^2) x j+
 (((-4:ℝ)+pval n*(pval n-4)-mass n)/3)*(VectorExchange.K x a)^2*(VectorExchange.K x b)^(n+2)*del i j
lemma kg_grad(n:ℕ){x a:P}(hz:0<x 0)(ha:a 0=0)(i:I):
 fgrad (fun w=>VectorExchange.K w a^(n+2)) x i=pval n*(VectorExchange.K x a)^(n+2)*v x a i:=by
 unfold fgrad dir
 rw [((kD hz ha i).fun_pow (n+2)).deriv]
 simp only [seg0,Nat.cast_add,Nat.cast_ofNat,show n+2-1=n+1 by omega,pval]
 rw [pow_succ _ (n+1)]
 field_simp [hz.ne'] <;>ring
lemma hC(n:ℕ)(a b x:P)(ab:Q a b≠0):hscale n a b x*C a b x=
 -4*pval n*(VectorExchange.K x a)^2*(VectorExchange.K x b)^(n+2)/((pval n+1)*(pval n+2)):=by
 unfold hscale C S VectorExchange.Mixed.weight
 have H1:pval n+1≠0:=by unfold pval;positivity
 have H2:pval n+2≠0:=by unfold pval;positivity
 rw [pow_succ _ (n+1)]
 field_simp [ab,H1,H2] <;>ring
/-- The actual massive tensor (trace-reversed) inverse: mass
(p²−4)/2 times (h+g trace(h)/3) from the Fierz–Pauli term.
The original scalar vertex includes the trace coefficient
(m₁²+m₂²−f₃)/2, so its reversed source is exactly below. -/
theorem actual_FP(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(ab:Q a b≠0)(i j:I):
 FP n a b x i j=physicalSource n a b x i j:=by
 rw [contracted n hz ha hb i j,hC n a b x ab]
 unfold physicalSource mass
 rw [scalarGrad hz ha i,scalarGrad hz ha j,kg_grad n hz hb j,kg_grad n hz hb i]
 unfold N D
 have H1:pval n+1≠0:=by unfold pval;positivity
 have H2:pval n+2≠0:=by unfold pval;positivity
 field_simp [H1,H2] <;>ring
theorem massless_special(a b:P):metric 0 a b=Graviton.metric a b:=by
 funext x i j
 unfold metric hscale Graviton.metric H S VectorExchange.Mixed.weight pval
 norm_num <;> ring <;> simp
end AdS5CFT4.Protected.Witten.Graviton.MixedTensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.actual_FP
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.massless_special
