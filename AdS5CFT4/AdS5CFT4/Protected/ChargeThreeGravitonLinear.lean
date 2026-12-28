import AdS5CFT4.Protected.ChargeThreeGravitonTraceSquare

/-! Actual operator linearity on the smooth selected frame fields.
Connection identities are used throughout the open positive-height
neighborhood before their derivatives are compared. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Three
open Real Filter VectorExchange
open scoped Topology

def scale2(c:ℝ)(h:T2):T2:=fun p i j=>c*h p i j
def add2(h g:T2):T2:=fun p i j=>h p i j+g p i j
def scale3(c:ℝ)(h:T3):T3:=fun p i j k=>c*h p i j k
def add3(h g:T3):T3:=fun p i j k=>h p i j k+g p i j k

def good2(h:T2):Prop:=∀(p:P),0<p 0→∀(k i j:I),regular (fun p=>h p i j) p k
def good3(h:T3):Prop:=∀(p:P),0<p 0→∀(q i j k:I),regular (fun p=>h p i j k) p q

lemma good2_add {h g:T2}(H:good2 h)(G:good2 g):good2 (add2 h g):=by intro p hz k i j;exact (H p hz k i j).add (G p hz k i j)
lemma good2_scale(c:ℝ){h:T2}(H:good2 h):good2 (scale2 c h):=by intro p hz k i j;exact (H p hz k i j).const_mul c
lemma good3_add {h g:T3}(H:good3 h)(G:good3 g):good3 (add3 h g):=by intro p hz q i j k;exact (H p hz q i j k).add (G p hz q i j k)
lemma good3_scale(c:ℝ){h:T3}(H:good3 h):good3 (scale3 c h):=by intro p hz q i j k;exact (H p hz q i j k).const_mul c

lemma d2_add {h g:T2}(H:good2 h)(G:good2 g){p:P}(hz:0<p 0)(k i j:I):
 d2 (add2 h g) p k i j=d2 h p k i j+d2 g p k i j:=by
 have E:=((H p hz k i j).hasDerivAt.add (G p hz k i j).hasDerivAt).deriv
 change deriv (fun t=>h (seg p k t) i j+g (seg p k t) i j) 0=_ at E
 unfold d2 add2 dir;rw [E];ring
lemma d2_scale(c:ℝ)(h:T2)(p:P)(k i j:I):d2 (scale2 c h) p k i j=c*d2 h p k i j:=by
 unfold d2 scale2 dir;rw [deriv_const_mul_field];ring
lemma d3_add {h g:T3}(H:good3 h)(G:good3 g){p:P}(hz:0<p 0)(q i j k:I):
 d3 (add3 h g) p q i j k=d3 h p q i j k+d3 g p q i j k:=by
 have E:=((H p hz q i j k).hasDerivAt.add (G p hz q i j k).hasDerivAt).deriv
 change deriv (fun t=>h (seg p q t) i j k+g (seg p q t) i j k) 0=_ at E
 unfold d3 add3 dir;rw [E];ring
lemma d3_scale(c:ℝ)(h:T3)(p:P)(q i j k:I):d3 (scale3 c h) p q i j k=c*d3 h p q i j k:=by
 unfold d3 scale3 dir;rw [deriv_const_mul_field];ring
lemma connection_add {h g:T2}(H:good2 h)(G:good2 g){p:P}(hz:0<p 0)(i j k:I):
 connection (add2 h g) p i j k=add3 (connection h) (connection g) p i j k:=by unfold connection add3;simp_rw [d2_add H G hz];ring
lemma connection_scale(c:ℝ)(h:T2):connection (scale2 c h)=scale3 c (connection h):=by
 funext p i j k;unfold connection scale3;simp_rw [d2_scale];ring

lemma same_d3 {h g:T3}(E:∀(p:P),0<p 0→∀i j k,h p i j k=g p i j k){p:P}(hz:0<p 0)(q i j k:I):
 d3 h p q i j k=d3 g p q i j k:=by
 have H:∀ᶠ t in 𝓝 (0:ℝ),0<seg p q t 0:=(pD p q 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
 have EQ:(fun t=>h (seg p q t) i j k)=ᶠ[𝓝 0] fun t=>g (seg p q t) i j k:=H.mono (fun _ ht=>E _ ht _ _ _)
 unfold d3 dir;rw [EQ.deriv_eq];simp_rw [E p hz]
lemma good3_same {h g:T3}(E:∀(p:P),0<p 0→∀i j k,h p i j k=g p i j k)(G:good3 g):good3 h:=by
 intro p hz q i j k
 have H:∀ᶠ t in 𝓝 (0:ℝ),0<seg p q t 0:=(pD p q 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
 have EQ:(fun t=>h (seg p q t) i j k)=ᶠ[𝓝 0] fun t=>g (seg p q t) i j k:=H.mono (fun _ ht=>E _ ht _ _ _)
 exact (G p hz q i j k).congr_of_eventuallyEq EQ

lemma good3_conn_add {h g:T2}(H:good2 h)(G:good2 g)(H':good3 (connection h))(G':good3 (connection g)):
 good3 (connection (add2 h g)):=good3_same (fun p hz=>connection_add H G hz) (good3_add H' G')
lemma good3_conn_scale(c:ℝ){h:T2}(H':good3 (connection h)):good3 (connection (scale2 c h)):=by rw [connection_scale];exact good3_scale c H'

theorem einstein_add {h g:T2}(H:good2 h)(G:good2 g)(HC:good3 (connection h))(GC:good3 (connection g)){p:P}(hz:0<p 0)(i j:I):
 einstein (add2 h g) p i j=einstein h p i j+einstein g p i j:=by
 have E(q i j k:I):d3 (connection (add2 h g)) p q i j k=d3 (connection h) p q i j k+d3 (connection g) p q i j k:=by
  rw [same_d3 (fun p hz=>connection_add H G hz) hz,d3_add HC GC hz]
 unfold einstein;simp_rw [E];simp only [add_sub_add_comm,Finset.sum_add_distrib];unfold add2;ring
lemma einstein_scale(c:ℝ)(h:T2)(p:P)(i j:I):einstein (scale2 c h) p i j=c*einstein h p i j:=by
 unfold einstein;rw [connection_scale];simp_rw [d3_scale,←mul_sub,←Finset.mul_sum];unfold scale2;ring

lemma old_good {a b:P}(ha:a 0=0)(hb:b 0=0):good2 (metric a b):=by
 intro p hz k i j
 exact ((regH hz ha hb k).mul (regD hz ha hb k i)).mul (regD hz ha hb k j)
lemma rank_good {a b:P}(ha:a 0=0)(hb:b 0=0):good2 (rank a b):=by
 intro p hz k i j
 have F:regular (f a b) p k:=by simpa only [one_mul] using regF hz ha hb 1 k
 exact ((F.mul (regD hz ha hb k i)).mul (regD hz ha hb k j))
lemma trace_good {a b:P}(ha:a 0=0)(hb:b 0=0):good2 (metricTrace a b):=by
 intro p hz k i j
 have F:regular (f a b) p k:=by simpa only [one_mul] using regF hz ha hb 1 k
 exact F.mul_const (del i j)

lemma old_conn_good {a b:P}(ha:a 0=0)(hb:b 0=0):good3 (connection (metric a b)):=by
 apply good3_same (fun p hz=>palatini hz ha hb)
 intro p hz q i j k;unfold gamma sum3
 exact ((triReg _ _ _ _ p q i j k (regH hz ha hb q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)).add
   (triReg _ _ _ _ p q i j k (regH hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k))).sub
   ((triReg _ _ _ _ p q i j k (regH hz ha hb q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)).div_const 2)
lemma rank_conn_good {a b:P}(ha:a 0=0)(hb:b 0=0):good3 (connection (rank a b)):=by
 apply good3_same (fun p hz=>palatini_rank hz ha hb)
 intro p hz q i j k;unfold gammaRank sum3
 exact ((triReg _ _ _ _ p q i j k (regF hz ha hb (3/2) q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)).add
   (triReg _ _ _ _ p q i j k (regF hz ha hb (3/2) q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k))).sub
   ((triReg _ _ _ _ p q i j k (regF hz ha hb 2 q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)).div_const 2)
lemma trace_conn_good {a b:P}(ha:a 0=0)(hb:b 0=0):good3 (connection (metricTrace a b)):=by
 apply good3_same (fun p hz=>trace_pal hz ha hb)
 intro p hz q i j k;unfold traceGamma
 have H:regular (f a b) p q:=by simpa only [one_mul] using regF hz ha hb 1 q
 exact H.mul ((((regN hz ha hb q j).mul_const (del k i)).add ((regN hz ha hb q k).mul_const (del i j))).sub ((regN hz ha hb q i).mul_const (del j k)))

#print axioms einstein_add
#print axioms einstein_scale
end AdS5CFT4.Protected.Witten.Graviton.Three
