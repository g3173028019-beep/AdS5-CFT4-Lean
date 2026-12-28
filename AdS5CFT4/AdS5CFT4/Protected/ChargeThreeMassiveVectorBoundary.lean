import AdS5CFT4.Protected.ChargeThreeMassiveVectorEquation
import AdS5CFT4.Protected.ChargeThreeVectorBoundary

/-! Actual separated massive-vector source and response at Δ=5.
The physical coordinate one-form has normalizable power z^4,
or z^5 in the orthonormal frame. The z^-5 frame-strength boundary
normalization is distinguished from the massless z^-3 flux.
No global uniqueness assertion for the full inhomogeneous Green
problem or an unspecified interacting KK coupling is used. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Three.Massive
open Real Filter
open scoped Topology

def distances(z:ℝ)(x a:E4):ℝ:=z^2+dist x a^2
def normPot(z:ℝ)(x a b:E4)(j:Fin 4):ℝ:=
 ((x j-b j)/distances z x b-(x j-a j)/distances z x a)/
 (4*dist a b^2*(distances z x a)^2*(distances z x b)^2)
def flux5(z:ℝ)(x a b:E4)(j:Fin 4):ℝ:=
 exterior (potential5 (coord 0 a) (coord 0 b)) (coord z x) 0 j.succ/z^5

lemma actual_covector_height{a b:E4}{z:ℝ}(hz:0<z)(ab:a≠b)(x:E4)(j:Fin 4):
 potential5 (coord 0 a) (coord 0 b) (coord z x) j.succ=z^5*normPot z x a b j:=by
 unfold potential5
 rw [basePotential]
 unfold normPot distances u w K v
 simp only [qcoord,coord0,coordS,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
 have E:del j.succ 0=0:=by simp [del]
 rw [E]
 have A:0<z^2+dist x a^2:=by positivity
 have B:0<z^2+dist x b^2:=by positivity
 field_simp [A.ne',B.ne',(dist_pos.mpr ab).ne']
 ring

theorem actual_response5{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(j:Fin 4):
 Tendsto (fun z:ℝ=>potential5 (coord 0 a) (coord 0 b) (coord z x) j.succ/z^5) (𝓝[>] 0)
 (𝓝 (Bdry3 x a b j/(4*dist x a^2*dist x b^2))):=by
 have A:distances 0 x a≠0:=by simp [distances,(dist_pos.mpr ha).ne']
 have B:distances 0 x b≠0:=by simp [distances,(dist_pos.mpr hb).ne']
 have C:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr ab).ne'
 have H:ContinuousAt (fun z:ℝ=>normPot z x a b j) 0:=by
  unfold normPot distances
  fun_prop (disch:=simp [(dist_pos.mpr ha).ne',(dist_pos.mpr hb).ne',(dist_pos.mpr ab).ne'])
 have E:normPot 0 x a b j=Bdry3 x a b j/(4*dist x a^2*dist x b^2):=by unfold normPot distances Bdry3;norm_num;ring
 rw [←E]
 apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hz':0<z:=hz
 rw [actual_covector_height hz' ab,div_eq_mul_inv]
 field_simp [hz'.ne']

theorem zero_nonnormalizable5{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(j:Fin 4):
 Tendsto (fun z:ℝ=>z*potential5 (coord 0 a) (coord 0 b) (coord z x) j.succ) (𝓝[>]0) (𝓝 0):=by
 have H:=actual_response5 ha hb ab j
 have Z0:ContinuousAt (fun z:ℝ=>z^6) 0:=by fun_prop
 have Z:Tendsto (fun z:ℝ=>z^6) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using Z0.tendsto.mono_left nhdsWithin_le_nhds
 have T:=Z.mul H
 rw [zero_mul] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hz':0<z:=hz
 field_simp [hz'.ne'] <;>ring

lemma pair_scaled{x a b:E4}(ha:x≠a)(hb:x≠b):
 Tendsto (fun z:ℝ=>u (coord 0 a) (coord 0 b) (coord z x)/z^2) (𝓝[>] 0)
 (𝓝 (1/(dist x a^2*dist x b^2))):=by
 have E:ContinuousAt (fun z:ℝ=>1/(distances z x a*distances z x b)) 0:=by
  unfold distances;fun_prop (disch:=simp [(dist_pos.mpr ha).ne',(dist_pos.mpr hb).ne'])
 have H:Tendsto (fun z:ℝ=>1/(distances z x a*distances z x b)) (𝓝[>]0) (𝓝 (1/(distances 0 x a*distances 0 x b))):=E.tendsto.mono_left nhdsWithin_le_nhds
 simp only [distances,zero_pow (by decide:(2:ℕ)≠0),zero_add] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hz':0<z:=hz
 unfold u K
 simp only [coord0,qcoord,sub_zero]
 have A:0<z^2+dist x a^2:=by positivity
 have B:0<z^2+dist x b^2:=by positivity
 field_simp [A.ne',B.ne',hz'.ne']

theorem boundary_flux5{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(j:Fin 4):
 Tendsto (fun z:ℝ=>flux5 z x a b j) (𝓝[>]0) (𝓝 (Bdry3 x a b j/(dist x a^2*dist x b^2))):=by
 have H:=(pair_scaled ha hb).mul (boundary_current ha hb ab j)
 have X:(1/(dist x a^2*dist x b^2))*Bdry3 x a b j=Bdry3 x a b j/(dist x a^2*dist x b^2):=by ring
 rw [X] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hz':0<z:=hz
 unfold flux5 flux
 rw [actual_proca_exterior hz (coord0 0 a) (coord0 0 b),field_strength hz (coord0 0 a) (coord0 0 b),strength5]
 field_simp [hz'.ne']

#print axioms actual_response5
#print axioms zero_nonnormalizable5
#print axioms boundary_flux5
end AdS5CFT4.Protected.Witten.VectorExchange.Three.Massive
