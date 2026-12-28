import AdS5CFT4.Protected.ChargeThreeGravitonRankSquare

/-! Genuine conformal trace term of the weight-three stress response.
It is needed to cancel the lower radial power in the rank-one
Palatini result, and must not be discarded as a pure gauge term. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Three
open Real Filter VectorExchange
open scoped Topology

def metricTrace(a b:P):T2:=fun p i j=>f a b p*del i j
lemma trace_first {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (metricTrace a b) p k i j=2*f a b p*N a b p k*del i j:=by
 have E:=((regF hz ha hb 1 k).hasDerivAt.mul_const (del i j)).deriv
 simp only [one_mul] at E
 have H:=df hz ha hb 1 k;simp only [one_mul] at H
 unfold d2 metricTrace fgrad dir at *;rw [E,del_symm k i,del_symm k j,del_symm 0 j]
 linear_combination (del i j)*H

def traceGamma(a b:P):T3:=fun p i j k=>f a b p*(N a b p j*del k i+N a b p k*del i j-N a b p i*del j k)
lemma trace_pal {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j k:I):
 connection (metricTrace a b) p i j k=traceGamma a b p i j k:=by
 unfold connection traceGamma;simp_rw [trace_first hz ha hb];ring

lemma grad_cov_N {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(q i:I):
 dcov (fun x j=>f a b x*N a b x j) p q i=f a b p*((5/2:ℝ)*N a b p q*N a b p i+D a b p q*D a b p i/2-2*del q i):=by
 have E:=((regF hz ha hb 1 q).hasDerivAt.fun_mul (regN hz ha hb q i).hasDerivAt).deriv
 simp only [one_mul,Pi.mul_apply,seg0] at E
 have H:=df hz ha hb 1 q;simp only [one_mul] at H
 have K:=dN hz ha hb q i
 unfold dcov fgrad dir at *;rw [E]
 linear_combination (N a b p i)*H+(f a b p)*K

def traceFrom(A:P→I→ℝ):T3:=fun p i j k=>A p j*del k i+A p k*del i j-A p i*del j k
lemma trace_from_eq(a b:P):traceGamma a b=traceFrom (fun p j=>f a b p*N a b p j):=by funext p i j k;unfold traceGamma traceFrom;ring

lemma d3_trace_from(A:P→I→ℝ)(p:P)(q i j k:I)
 (hi:regular (fun p=>A p i) p q)(hj:regular (fun p=>A p j) p q)(hk:regular (fun p=>A p k) p q):
 d3 (traceFrom A) p q i j k=dcov A p q j*del k i+dcov A p q k*del i j-dcov A p q i*del j k:=by
 have E:=(((hj.hasDerivAt.mul_const (del k i)).fun_add (hk.hasDerivAt.mul_const (del i j))).fun_sub (hi.hasDerivAt.mul_const (del j k))).deriv
 unfold d3 traceFrom dcov dir;rw [E]
 simp only [seg0];rw [del_symm q i,del_symm q j,del_symm q k,del_symm 0 i,del_symm 0 j,del_symm 0 k];ring

lemma trace_true_curv {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(q i j k:I):
 d3 (connection (metricTrace a b)) p q i j k=d3 (traceGamma a b) p q i j k:=by
 have H:∀ᶠ t in 𝓝 (0:ℝ),0<seg p q t 0:=(pD p q 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
 have E:(fun t=>connection (metricTrace a b) (seg p q t) i j k)=ᶠ[𝓝 0]fun t=>traceGamma a b (seg p q t) i j k:=H.mono (fun _ h=>trace_pal h ha hb i j k)
 unfold d3 dir;rw [E.deriv_eq];simp_rw [trace_pal hz ha hb]

def bt(n d:P)(i j:I):ℝ:=(5/2:ℝ)*(n i*n j)+d i*d j/2-2*del i j
def ricTrace(n d:P)(i j k:I):ℝ:= -bt n d k k*del i j+bt n d k i*del k j+bt n d k j*del k i-bt n d i j*del k k

lemma trace_curv_component {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j k:I):
 d3 (connection (metricTrace a b)) p k k i j-d3 (connection (metricTrace a b)) p j k i k=f a b p*ricTrace (N a b p) (D a b p) i j k:=by
 have R(q j:I):regular (fun p=>f a b p*N a b p j) p q:=by
  have H:regular (f a b) p q:=by simpa only [one_mul] using regF hz ha hb 1 q
  exact H.mul (regN hz ha hb q j)
 simp_rw [trace_true_curv hz ha hb,trace_from_eq]
 rw [d3_trace_from _ _ _ _ _ _ (R k k) (R k i) (R k j),d3_trace_from _ _ _ _ _ _ (R j k) (R j i) (R j k)]
 simp_rw [grad_cov_N hz ha hb,del_self]
 unfold ricTrace bt;rw [del_symm j i,del_symm j k,del_symm i k,del_self];ring

/-- An independently varied conformal component. The coefficient of
its trace is 10+4C in the actual AdS₅ frame. -/
theorem actual_trace_square {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 einstein (metricTrace a b) p i j=f a b p*(-(15/2:ℝ)*N a b p i*N a b p j-
 (3/2:ℝ)*D a b p i*D a b p j+(10+4*C a b p)*del i j):=by
 have A:=NN hz ha hb;have E:=DD hz ha hb;unfold inner5 at A E
 unfold einstein;simp_rw [trace_curv_component hz ha hb,←Finset.mul_sum]
 -- Contract the genuine five-index trace in invariant form.
 have Q(n d:P)(i j:I):
 (∑k:I,ricTrace n d i j k)=-(15/2:ℝ)*n i*n j-(3/2:ℝ)*d i*d j+
  (16-(5/2:ℝ)*(∑k:I,n k*n k)-(∑k:I,d k*d k)/2)*del i j:=by
  have E(i j:I): (∑k:I,bt n d k i*del k j)=bt n d j i:=by
   simp_rw [mul_comm (bt n d _ i) (del _ j)]
   exact delta_contract (fun k=>bt n d k i) j
  have H:(∑k:I,bt n d k k)=(5/2:ℝ)*(∑k:I,n k*n k)+(∑k:I,d k*d k)/2-10:=by
   simp only [bt,del_self,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,mul_one];norm_num
  unfold ricTrace
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_neg_distrib,del_self,mul_one]
  rw [Finset.sum_neg_distrib,H,E,E];unfold bt;rw [del_symm j i];norm_num;ring

 rw [Q,A,E];unfold metricTrace;ring

#print axioms actual_trace_square
end AdS5CFT4.Protected.Witten.Graviton.Three
