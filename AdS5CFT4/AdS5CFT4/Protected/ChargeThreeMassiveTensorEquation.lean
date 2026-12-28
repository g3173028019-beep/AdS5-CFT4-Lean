import AdS5CFT4.Protected.ChargeThreeGravitonEquation

/-! Distinct massive spin-two response at m²L²=12, Δ=6.
The original trace-reversed Fierz–Pauli equation uses the mass term
m²(h+g tr(h)/3)/2. The actual rank-square Einstein curvature was
independently differentiated in all 25 components. Its lower rank
term cancels against this genuine new mass term; the external
trace-reversed source is now −6 K₃(a)K₃(b) g, not the massless −2
source. The inhomogeneous bulk trace is retained. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Three.Massive
open Real Filter VectorExchange

def response6(a b:P):T2:=scale2 (c2 a b) (rank a b)
def bulkTrace(a b x:P):ℝ:=∑i:I,response6 a b x i i
def FP6(a b x:P)(i j:I):ℝ:=einstein (response6 a b) x i j+6*(response6 a b x i j+bulkTrace a b x/3*del i j)
def source6(a b x:P)(i j:I):ℝ:=
 fgrad (fun w=>VectorExchange.K w a^3) x i*fgrad (fun w=>VectorExchange.K w b^3) x j+
 fgrad (fun w=>VectorExchange.K w b^3) x i*fgrad (fun w=>VectorExchange.K w a^3) x j-
 6*(VectorExchange.K x a)^3*(VectorExchange.K x b)^3*del i j

lemma original_FP_mass_trace:
 ((-3:ℝ)+(-3)-12)/3= -6:=by norm_num

lemma response6_read(a b x:P)(i j:I):response6 a b x i j=c2 a b*f a b x*D a b x i*D a b x j:=by
 unfold response6 scale2 rank;ring

lemma full_trace6{a b x:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(ab:Q a b≠0):
 bulkTrace a b x= -(6/5:ℝ)*(S a b x)^3:=by
 unfold bulkTrace
 simp_rw [response6_read,mul_assoc,←Finset.mul_sum]
 change c2 a b*(f a b x*inner5 (D a b x) (D a b x))=_
 rw [DD hz ha hb]
 unfold c2 f C
 field_simp [ab]
 ring

theorem actual_FP6{a b x:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(ab:Q a b≠0)(i j:I):
 FP6 a b x i j=source6 a b x i j:=by
 unfold FP6
 rw [full_trace6 hz ha hb ab,response6_read]
 unfold response6
 rw [einstein_scale,actual_rank_square hz ha hb]
 unfold source6
 simp_rw [gradient33 hz ha,gradient33 hz hb]
 unfold c2 f C S D N
 field_simp [ab]
 ring

lemma standard_branch6(d:ℝ)(hd:4≤d):d*(d-4)=12↔d=6:=by
 constructor
 · intro E
   have Z:(d-6)*(d+2)=0:=by nlinarith
   rcases mul_eq_zero.mp Z with z|z <;>linarith
 · intro e;rw [e];norm_num

#print axioms actual_FP6
#print axioms full_trace6
end AdS5CFT4.Protected.Witten.Graviton.Three.Massive
