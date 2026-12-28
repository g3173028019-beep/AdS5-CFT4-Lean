import AdS5CFT4.Protected.MixedTensorExchangeEquation
import AdS5CFT4.Protected.MixedProcaExchangeBoundary
/-! Boundary normalizable branch of the actual full mixed spin-two
inverse, with a separate four-dimensional traceless read. Its
frame power is Δ=p+2 and coordinate two-form power is Δ−2=p.
The original bulk trace is *not* dropped; it is explicitly fixed
by the two scalar source profiles. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.MixedTensor
open Real Filter VectorExchange
open VectorExchange.Mixed
open scoped Topology
def depthDiff(z:ℝ)(u a b:E4)(j:Fin 4):ℝ:=
 (u j-a j)/radialDen z u a-(u j-b j)/radialDen z u b
def depthScale(n:ℕ)(z:ℝ)(u a b:E4):ℝ:=
 -8*pval n/((pval n+1)*(pval n+2)*dist a b^2*radialDen z u a*(radialDen z u b)^(n+1))
def depthTensor(n:ℕ)(z:ℝ)(u a b:E4)(i j:Fin 4):ℝ:=depthScale n z u a b*depthDiff z u a b i*depthDiff z u a b j
lemma metric_at_depth(n:ℕ){z:ℝ}(hz:0<z)(u a b:E4)(ab:a≠b)(i j:Fin 4):
 metric n (coord 0 a) (coord 0 b) (coord z u) i.succ j.succ/z^(n+4)=depthTensor n z u a b i j:=by
 have A:=denominator_pos hz u a
 have B:=denominator_pos hz u b
 have H1:pval n+1≠0:=by unfold pval;positivity
 have H2:pval n+2≠0:=by unfold pval;positivity
 unfold metric hscale weight D VectorExchange.K v
 simp only [coord0,coordS,qcoord,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add,denominator_read]
 simp only [show del i.succ 0=0 by simp [del],show del j.succ 0=0 by simp [del]]
 rw [div_pow,pow_succ z (n+3),pow_succ z (n+2),pow_succ z (n+1)]
 unfold depthTensor depthScale depthDiff
 field_simp [hz.ne',A.ne',B.ne',H1,H2,(dist_pos.mpr ab).ne'] <;>ring
lemma continuous_depth(n:ℕ){u a b:E4}(ua:u≠a)(ub:u≠b)(ab:a≠b)(i j:Fin 4):
 ContinuousAt (fun z=>depthTensor n z u a b i j) 0:=by
 have A:radialDen 0 u a≠0:=by simp [radialDen,(dist_pos.mpr ua).ne']
 have B:radialDen 0 u b≠0:=by simp [radialDen,(dist_pos.mpr ub).ne']
 have C:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr ab).ne'
 have H1:pval n+1≠0:=by unfold pval;positivity
 have H2:pval n+2≠0:=by unfold pval;positivity
 unfold depthTensor depthScale depthDiff radialDen
 fun_prop (disch:=first | exact A | exact B | exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero H1 H2) C) A) (pow_ne_zero _ B) | positivity)
/-- Unprojected frame metric at all separated boundary locations;
its finite limit after z^(p+2) removal verifies the normalizable
spin-two branch without treating the off-shell trace as zero. -/
theorem normalizable_metric(n:ℕ){u a b:E4}(ua:u≠a)(ub:u≠b)(ab:a≠b)(i j:Fin 4):
 Tendsto (fun z=>metric n (coord 0 a) (coord 0 b) (coord z u) i.succ j.succ/z^(n+4))
 (𝓝[>] (0:ℝ)) (𝓝 (depthTensor n 0 u a b i j)):=by
 apply ((continuous_depth n ua ub ab i j).tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz using (metric_at_depth n hz u a b ab i j).symm
/-- The source-determined full trace belongs to the interacting
inhomogeneous solution. A homogeneous TT field cannot replace it
in the second off-shell vertex. -/
theorem physical_trace(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(ab:Q a b≠0):
 trace n a b x= -8*pval n*(VectorExchange.K x a)^2*(VectorExchange.K x b)^(n+2)/((pval n+1)*(pval n+2)):=by
 rw [actual_trace n hz ha hb,show hscale n a b x*(2*C a b x)=2*(hscale n a b x*C a b x) by ring,hC n a b x ab]
 ring
def depthST(n:ℕ)(z:ℝ)(u a b:E4)(i j:Fin 4):ℝ:=
 depthTensor n z u a b i j-(if i=j then 1 else 0)*(∑ k:Fin 4,depthTensor n z u a b k k)/4
theorem ST_trace_zero(n:ℕ)(z:ℝ)(u a b:E4):(∑ k:Fin 4,depthST n z u a b k k)=0:=by
 unfold depthST; simp only [ite_true,one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring
theorem ST_limit(n:ℕ){u a b:E4}(ua:u≠a)(ub:u≠b)(ab:a≠b)(i j:Fin 4):
 Tendsto (fun z=>(metric n (coord 0 a) (coord 0 b) (coord z u) i.succ j.succ-
 (if i=j then 1 else 0)*(∑ k:Fin 4,metric n (coord 0 a) (coord 0 b) (coord z u) k.succ k.succ)/4)/z^(n+4))
 (𝓝[>] (0:ℝ)) (𝓝 (depthST n 0 u a b i j)):=by
 have C:ContinuousAt (fun z=>depthST n z u a b i j) 0:=by
   unfold depthST
   simp only [Fin.sum_univ_four]
   have A:=continuous_depth n ua ub ab (0:Fin 4) 0
   have B:=continuous_depth n ua ub ab (1:Fin 4) 1
   have C:=continuous_depth n ua ub ab (2:Fin 4) 2
   have Dd:=continuous_depth n ua ub ab (3:Fin 4) 3
   have E:=continuous_depth n ua ub ab i j
   exact E.sub (((A.add B |>.add C).add Dd).const_mul (if i=j then 1 else 0) |>.div_const 4)
 apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 unfold depthST
 simp_rw [←metric_at_depth n hz u a b ab]
 rw [div_eq_mul_inv,show (∑ k:Fin 4,metric n (coord 0 a) (coord 0 b) (coord z u) k.succ k.succ/z^(n+4))=
 ((∑ k:Fin 4,metric n (coord 0 a) (coord 0 b) (coord z u) k.succ k.succ)/z^(n+4)) by rw [Finset.sum_div]]
 ring
end AdS5CFT4.Protected.Witten.Graviton.MixedTensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.normalizable_metric
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.physical_trace
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.ST_limit
