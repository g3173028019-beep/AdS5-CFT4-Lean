import AdS5CFT4.Protected.MixedProcaExchangeEquation
import AdS5CFT4.Protected.VectorExchangeBoundary
/-! True source-free separated boundary read of the mixed Proca
inverse. The frame tangent Aᵢ scales as z^(p+1), hence the coordinate
one-form scales as z^p and is on the normalizable Δ=p+1 branch.
Actual canonical F-frame flux is proportional to the same coefficient.
This checks local source/boundary behaviour, not Green uniqueness. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Mixed
open Real Filter
open scoped Topology
def radialDen(z:ℝ)(u a:E4):ℝ:=z^2+dist u a^2
lemma denominator_read(z:ℝ)(u a:E4):z^2+dist u a^2=radialDen z u a:=rfl
def boundaryShape(n:ℕ)(u a b:E4)(j:Fin 4):ℝ:=
 ((u j-b j)/dist u b^2-(u j-a j)/dist u a^2)/
 (dist a b^2*dist u a^2*(dist u b^2)^(n+1))
def atDepth(n:ℕ)(z:ℝ)(u a b:E4)(j:Fin 4):ℝ:=
 ((u j-b j)/radialDen z u b-(u j-a j)/radialDen z u a)/
 (dist a b^2*radialDen z u a*(radialDen z u b)^(n+1))
def fluxDepth(n:ℕ)(z:ℝ)(u a b:E4)(j:Fin 4):ℝ:=
 ((1-2*z^2/radialDen z u a)*(u j-b j)/radialDen z u b-
  (1-2*z^2/radialDen z u b)*(u j-a j)/radialDen z u a)/
 (dist a b^2*radialDen z u a*(radialDen z u b)^(n+1))
lemma denominator_pos{z:ℝ}(hz:0<z)(u a:E4):0<radialDen z u a:=by unfold radialDen;positivity
lemma atDepth_potential(n:ℕ){z:ℝ}(hz:0<z)(u a b:E4)(d:a≠b)(j:Fin 4):
 potential n (coord 0 a) (coord 0 b) (coord z u) j.succ/z^(n+3)=atDepth n z u a b j/((n:ℝ)+2):=by
 have A:=denominator_pos hz u a
 have B:=denominator_pos hz u b
 have hp:((n:ℝ)+2)≠0:=by positivity
 unfold potential weight diffV K v
 simp only [coordS,coord0,qcoord,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
 rw [show del j.succ 0=0 by simp [del]]
 simp only [denominator_read]
 rw [div_pow,pow_succ z (n+2),pow_succ z (n+1)]
 unfold atDepth
 field_simp [hz.ne',A.ne',B.ne',hp,(dist_pos.mpr d).ne'] <;>ring
lemma actual_flux_depth(n:ℕ){z:ℝ}(hz:0<z)(u a b:E4)(d:a≠b)(j:Fin 4):
 exterior (potential n (coord 0 a) (coord 0 b)) (coord z u) 0 j.succ/z^(n+3)=fluxDepth n z u a b j:=by
 have A:=denominator_pos hz u a
 have B:=denominator_pos hz u b
 have dQ:Q (coord 0 a) (coord 0 b)≠0:=by rw [qcoord];simp [(dist_pos.mpr d).ne']
 rw [actual_curl n (x:=coord z u) (by simpa using hz) (coord0 0 a) (coord0 0 b) dQ]
 unfold strength weight biv K v
 simp only [coordS,coord0,qcoord,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add,del_self]
 rw [show del j.succ 0=0 by simp [del]]
 simp only [denominator_read]
 rw [div_pow,pow_succ z (n+2),pow_succ z (n+1)]
 unfold fluxDepth
 field_simp [hz.ne',A.ne',B.ne',(dist_pos.mpr d).ne'] <;>ring
theorem normalizable_response(n:ℕ){u a b:E4}(ha:u≠a)(hb:u≠b)(d:a≠b)(j:Fin 4):
 Tendsto (fun z=>potential n (coord 0 a) (coord 0 b) (coord z u) j.succ/z^(n+3)) (𝓝[>] (0:ℝ))
 (𝓝 (boundaryShape n u a b j/((n:ℝ)+2))) :=by
 have A:radialDen 0 u a≠0:=by simp [radialDen,(dist_pos.mpr ha).ne']
 have B:radialDen 0 u b≠0:=by simp [radialDen,(dist_pos.mpr hb).ne']
 have D:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr d).ne'
 have hp:((n:ℝ)+2)≠0:=by positivity
 have C:ContinuousAt (fun z=>atDepth n z u a b j/((n:ℝ)+2)) 0:=by
   unfold atDepth radialDen;fun_prop (disch:=first | exact A | exact B | exact mul_ne_zero (mul_ne_zero D A) (pow_ne_zero _ B) | positivity | exact hp)
 have V:atDepth n 0 u a b j=boundaryShape n u a b j:=by simp [atDepth,radialDen,boundaryShape]
 rw [←V]
 apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z h;exact (atDepth_potential n h u a b d j).symm
theorem canonical_flux(n:ℕ){u a b:E4}(ha:u≠a)(hb:u≠b)(d:a≠b)(j:Fin 4):
 Tendsto (fun z=>exterior (potential n (coord 0 a) (coord 0 b)) (coord z u) 0 j.succ/z^(n+3))
 (𝓝[>] (0:ℝ)) (𝓝 (boundaryShape n u a b j)):=by
 have A:radialDen 0 u a≠0:=by simp [radialDen,(dist_pos.mpr ha).ne']
 have B:radialDen 0 u b≠0:=by simp [radialDen,(dist_pos.mpr hb).ne']
 have D:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr d).ne'
 have C:ContinuousAt (fun z=>fluxDepth n z u a b j) 0:=by
   unfold fluxDepth radialDen;fun_prop (disch:=first | exact A | exact B | exact mul_ne_zero (mul_ne_zero D A) (pow_ne_zero _ B) | positivity)
 have V:fluxDepth n 0 u a b j=boundaryShape n u a b j:=by simp [fluxDepth,radialDen,boundaryShape]
 rw [←V]
 apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z h;exact (actual_flux_depth n h u a b d j).symm
end AdS5CFT4.Protected.Witten.VectorExchange.Mixed
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.normalizable_response
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.canonical_flux
