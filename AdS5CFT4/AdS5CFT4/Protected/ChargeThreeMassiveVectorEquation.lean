import AdS5CFT4.Protected.ChargeThreeVectorEquation

/-! Massive spin-one equal-pair response at m²L²=8 (standard Δ=5
branch). This is an independent sourced Proca solution for the
actual 33 scalar current, not just deleting the spin-one massless
exchange pole. Both exterior derivative and Proca mass term are
taken in the original orthonormal chart. The specific KK angular
coupling to the physical heavy vector is a separate input. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Three.Massive
open Real Filter
open scoped Topology

def potential5(a b p:P)(j:I):ℝ:=u a b p/2*potential a b p j
def strength5(a b p:P)(i j:I):ℝ:=u a b p*wedge a b p i j

lemma cov5{a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 dcov (potential5 a b) p i j=u a b p/2*dcov (potential a b) p i j+u a b p*sumV a b p i/2*potential a b p j:=by
 unfold dcov potential5 dir
 rw [(((uD hz ha hb i).div_const 2).fun_mul (potential_reg hz ha hb i j).hasDerivAt).deriv]
 simp only [seg0]
 field_simp [hz.ne']
 ring

theorem actual_proca_exterior{a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 exterior (potential5 a b) p i j=strength5 a b p i j:=by
 unfold exterior
 rw [cov5 hz ha hb,cov5 hz ha hb]
 calc _=u a b p/2*exterior (potential a b) p i j+u a b p/2*(sumV a b p i*potential a b p j-sumV a b p j*potential a b p i):=by unfold exterior;ring
      _=_:=by
       rw [field_strength hz ha hb,basePotential,basePotential,baseWedge]
       unfold strength5
       rw [baseWedge]
       ring

lemma cov_strength5{a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (strength5 a b) p k i j=u a b p*d2 (wedge a b) p k i j+
 u a b p*sumV a b p k*wedge a b p i j:=by
 unfold d2 strength5 dir
 rw [((uD hz ha hb k).fun_mul (wedge_reg hz ha hb k i j).hasDerivAt).deriv]
 simp only [seg0]
 field_simp [hz.ne']
 ring

lemma real_divergence5{a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(d:Q a b≠0)(j:I):
 -divergence (strength5 a b) p j+8*potential5 a b p j=J a b p j:=by
 unfold divergence
 simp_rw [cov_strength5 hz ha hb,Finset.sum_add_distrib,←Finset.mul_sum]
 have E(i:I):u a b p*sumV a b p i*wedge a b p i j=u a b p*(sumV a b p i*wedge a b p i j):=by ring
 simp_rw [E,←Finset.mul_sum]
 change -(u a b p*divergence (wedge a b) p j+u a b p*∑ i:I,sumV a b p i*wedge a b p i j)+8*potential5 a b p j=_
 rw [div_wedge hz ha hb d,current_evaluated hz ha hb,contraction hz ha hb,original_current hz ha hb]
 unfold potential5
 rw [basePotential]
 unfold u w
 field_simp [d]
 ring

theorem actual_proca_33{a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(d:Q a b≠0)(j:I):
 -divergence (exterior (potential5 a b)) p j+8*potential5 a b p j=J a b p j:=by
 have E(k i j:I):d2 (exterior (potential5 a b)) p k i j=d2 (strength5 a b) p k i j:=by
  have C:∀ᶠ t:ℝ in 𝓝 0,0<seg p k t 0:=(pD p k 0).continuousAt.eventually (by simpa using lt_mem_nhds hz)
  have H:(fun t=>exterior (potential5 a b) (seg p k t) i j)=ᶠ[𝓝 0] fun t=>strength5 a b (seg p k t) i j:=
    C.mono fun t h=>actual_proca_exterior h ha hb i j
  unfold d2 dir
  rw [H.deriv_eq]
  simp_rw [actual_proca_exterior hz ha hb]
 unfold divergence
 simp_rw [E]
 exact real_divergence5 hz ha hb d j

lemma standard_mass_branch(x:ℝ)(h:3≤x):
 (x-1)*(x-3)=8 ↔ x=5:=by
 constructor
 · intro E
   have Z:(x-5)*(x+1)=0:=by nlinarith
   rcases mul_eq_zero.mp Z with y|y <;> linarith
 · intro e;rw [e];norm_num

#print axioms actual_proca_exterior
#print axioms actual_proca_33
end AdS5CFT4.Protected.Witten.VectorExchange.Three.Massive
