import AdS5CFT4.Protected.ChargeThreeMassiveTensorEquation
import AdS5CFT4.Protected.MixedTensorExchangeBoundary

/-! Genuine separated Δ=6 massive spin-two normalizable branch.
The spatial frame response has z^6, the coordinate tensor z^4,
and the nonnormalizable source z^-2 in frame units vanishes.
The full bulk trace remains fixed by the source and is not replaced
by a TT propagator. A four-dimensional traceless boundary read is
taken separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Three.Massive
open Real Filter VectorExchange
open VectorExchange.Mixed (radialDen denominator_pos denominator_read)
open Graviton.MixedTensor (depthDiff)
open scoped Topology

def depth6(z:ℝ)(x a b:E4)(i j:Fin 4):ℝ:=
 (-6/(5*dist a b^2*(radialDen z x a)^2*(radialDen z x b)^2))*depthDiff z x a b i*depthDiff z x a b j

lemma actual_height6{z:ℝ}(hz:0<z)(x a b:E4)(ab:a≠b)(i j:Fin 4):
 response6 (coord 0 a) (coord 0 b) (coord z x) i.succ j.succ/z^6=depth6 z x a b i j:=by
 have A:=denominator_pos hz x a
 have B:=denominator_pos hz x b
 rw [response6_read]
 unfold c2 f S D VectorExchange.K v
 simp only [coord0,coordS,qcoord,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add,denominator_read]
 simp only [show del i.succ 0=0 by simp [del],show del j.succ 0=0 by simp [del]]
 unfold depth6 depthDiff
 field_simp [hz.ne',A.ne',B.ne',(dist_pos.mpr ab).ne']
 ring

lemma continuous6{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(i j:Fin 4):
 ContinuousAt (fun z:ℝ=>depth6 z x a b i j) 0:=by
 unfold depth6 depthDiff radialDen
 fun_prop (disch:=simp [(dist_pos.mpr ha).ne',(dist_pos.mpr hb).ne',(dist_pos.mpr ab).ne'])

theorem actual_normalizable6{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(i j:Fin 4):
 Tendsto (fun z:ℝ=>response6 (coord 0 a) (coord 0 b) (coord z x) i.succ j.succ/z^6)
 (𝓝[>]0) (𝓝 (depth6 0 x a b i j)):=by
 apply ((continuous6 ha hb ab i j).tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz using (actual_height6 hz x a b ab i j).symm

theorem zero_source6{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(i j:Fin 4):
 Tendsto (fun z:ℝ=>z^2*response6 (coord 0 a) (coord 0 b) (coord z x) i.succ j.succ) (𝓝[>]0) (𝓝 0):=by
 have Z:ContinuousAt (fun z:ℝ=>z^8) 0:=by fun_prop
 have W:Tendsto (fun z:ℝ=>z^8) (𝓝[>]0) (𝓝 0):=by simpa using Z.tendsto.mono_left nhdsWithin_le_nhds
 have H:=W.mul (actual_normalizable6 ha hb ab i j)
 rw [zero_mul] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have h:0<z:=hz
 field_simp [h.ne']

def depthST6(z:ℝ)(x a b:E4)(i j:Fin 4):ℝ:=
 depth6 z x a b i j-(if i=j then 1 else 0)*(∑k:Fin 4,depth6 z x a b k k)/4
lemma depthST6_trace(z:ℝ)(x a b:E4):(∑i:Fin 4,depthST6 z x a b i i)=0:=by
 unfold depthST6
 simp only [ite_true,one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring

theorem actual_ST_response6{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(i j:Fin 4):
 Tendsto (fun z:ℝ=>(response6 (coord 0 a) (coord 0 b) (coord z x) i.succ j.succ-
 (if i=j then 1 else 0)*(∑k:Fin 4,response6 (coord 0 a) (coord 0 b) (coord z x) k.succ k.succ)/4)/z^6)
 (𝓝[>]0) (𝓝 (depthST6 0 x a b i j)):=by
 have C:ContinuousAt (fun z:ℝ=>depthST6 z x a b i j) 0:=by
  unfold depthST6
  simp only [Fin.sum_univ_four]
  exact (continuous6 ha hb ab i j).sub (((((continuous6 ha hb ab 0 0).add (continuous6 ha hb ab 1 1)).add (continuous6 ha hb ab 2 2)).add (continuous6 ha hb ab 3 3)).const_mul (if i=j then 1 else 0)|>.div_const 4)
 apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 unfold depthST6
 simp_rw [←actual_height6 hz x a b ab]
 rw [←Finset.sum_div]
 ring

#print axioms actual_normalizable6
#print axioms zero_source6
#print axioms actual_ST_response6
end AdS5CFT4.Protected.Witten.Graviton.Three.Massive
