import AdS5CFT4.Protected.ChargeThreeGravitonLinear

/-! Solve the original trace-reversed Einstein source for external
charge three. The solution contains a rank-one power, the lower BF
source response and a genuine trace component. Their unwanted lower
powers cancel in all 25 frame components of δRic+4h. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Three
open Real Filter VectorExchange

def c1(a b:P):ℝ:=3/(4*Q a b)
def c2(a b:P):ℝ:= -3/(10*Q a b)
def ct(a b:P):ℝ:=1/(5*Q a b)
def response33(a b:P):T2:=add2 (add2 (scale2 (c1 a b) (metric a b)) (scale2 (c2 a b) (rank a b))) (scale2 (ct a b) (metricTrace a b))
def source33(a b:P)(p:P)(i j:I):ℝ:=
 fgrad (fun w=>VectorExchange.K w a^3) p i*fgrad (fun w=>VectorExchange.K w b^3) p j+
 fgrad (fun w=>VectorExchange.K w b^3) p i*fgrad (fun w=>VectorExchange.K w a^3) p j-
 2*(VectorExchange.K p a)^3*(VectorExchange.K p b)^3*del i j
lemma gradient33 {a p:P}(hz:0<p 0)(ha:a 0=0)(i:I):
 fgrad (fun w=>VectorExchange.K w a^3) p i=3*(VectorExchange.K p a)^3*v p a i:=by
 unfold fgrad dir;rw [((kD hz ha i).fun_pow 3).deriv];simp only [seg0];norm_num;field_simp [hz.ne']

theorem true_Einstein33 {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(ab:Q a b≠0)(i j:I):
 einstein (response33 a b) p i j=source33 a b p i j:=by
 have H:=good2_scale (c1 a b) (old_good ha hb)
 have J:=good2_scale (c2 a b) (rank_good ha hb)
 have K:=good2_scale (ct a b) (trace_good ha hb)
 have HC:=good3_conn_scale (c1 a b) (old_conn_good ha hb)
 have JC:=good3_conn_scale (c2 a b) (rank_conn_good ha hb)
 have KC:=good3_conn_scale (ct a b) (trace_conn_good ha hb)
 unfold response33
 rw [einstein_add (good2_add H J) K (good3_conn_add H J HC JC) KC hz,einstein_add H J HC JC hz]
 simp_rw [einstein_scale,contracted hz ha hb,actual_rank_square hz ha hb,actual_trace_square hz ha hb]
 unfold source33;simp_rw [gradient33 hz ha,gradient33 hz hb]
 rw [hc a b p ab];unfold c1 c2 ct f C S D N
 field_simp [ab];ring

/-- Component readout on the actual local solution. Its trace term
cannot be identified with the single BF graviton response. -/
theorem response_components(a b p:P)(ab:Q a b≠0)(i j:I):
 response33 a b p i j=-(S a b p/(4*(Q a b)^2)+3*S a b p^2/(10*Q a b))*D a b p i*D a b p j+
 S a b p^2/(5*Q a b)*del i j:=by
 unfold response33 add2 scale2 c1 c2 ct metric rank metricTrace H f
 field_simp [ab];ring

#print axioms true_Einstein33
#print axioms response_components
end AdS5CFT4.Protected.Witten.Graviton.Three
