import AdS5CFT4.Protected.ThreeEdgeLocalCorrelator
import AdS5CFT4.Protected.S5FlavorActualIsometry

/-! Angular locality of the genuinely measured three-edge correlator.
Its finite-color factor is left exact and arbitrary. Every actual
complex-null polarization at the three vertices contributes the same
measured S⁵ triple integral, with the known factorial normalization.
Finite sums remove dependence on the chosen null source decomposition;
there is no arbitrary-bridge planar color-counting assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeEdgeAngular
open MvPolynomial Finset MeasureTheory OneBridge RoundFive RoundFive.GeneralMoment KK.Polarization MixedExchange
open S5Packet
open scoped Classical ComplexConjugate
variable {N:ℕ}

theorem genuine_local_angular(a b c:Six)(ha:scalar a a=0)(hb:scalar b b=0)(hc:scalar c c=0)
 (k q r:ℕ)(S₀ F G:Col N)(HS:S₀.IsHomogeneous (k+r))(HF:F.IsHomogeneous (k+q)):
 (sphereTriple k q r:ℂ)*physicalThree a b c k S₀ F G=
 multiJoinedWick k S₀ F G*(∫s:S,harmonic a s^(k+r)*harmonic b s^(k+q)*harmonic c s^(q+r) ∂angular):=by
 rw [all_three_flavor a b c k S₀ F G _ _ HS HF,all_null a b c ha hb hc]
 unfold tensorInvariant
 rw [show k+r-k=r by omega,show k+q-k=q by omega,scalar_symm b a];ring

def packetThree(k:ℕ)(S F G:Col N)(a b c:Null→₀ℂ):ℂ:=
 ∑u∈a.support,∑v∈b.support,∑w∈c.support,a u*b v*c w*physicalThree u.val v.val w.val k S F G

lemma angularSum_eval(j:ℕ)(c:Null→₀ℂ)(s:S):eval (real6 s) (angularSum j c)=∑v∈c.support,c v*harmonic v.val s^j:=by
 unfold angularSum;simp [map_sum,map_mul,map_pow,read_lin,harmonic]

theorem full_packets_local(k q r:ℕ)(S₀ F G:Col N)(HS:S₀.IsHomogeneous (k+r))(HF:F.IsHomogeneous (k+q))(a b c:Null→₀ℂ):
 (sphereTriple k q r:ℂ)*packetThree k S₀ F G a b c=multiJoinedWick k S₀ F G*
 (∫s:S,eval (real6 s) (angularSum (k+r) a)*eval (real6 s) (angularSum (k+q) b)*eval (real6 s) (angularSum (q+r) c) ∂angular):=by
 have I(u v w:Null):Integrable (fun s:S=>harmonic u.val s^(k+r)*harmonic v.val s^(k+q)*harmonic w.val s^(q+r)) angular:=by
  have H(a:Six):Continuous (harmonic a):=by
   have E:harmonic a=fun s=>evalCF (lin a) s:=by
    funext s;rw [evalCF_at,read_lin];rfl
   rw [E];exact (evalCF _).continuous
  exact (((H _).pow _).mul ((H _).pow _)).mul ((H _).pow _) |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have E(s:S):eval (real6 s) (angularSum (k+r) a)*eval (real6 s) (angularSum (k+q) b)*eval (real6 s) (angularSum (q+r) c)=
 ∑u∈a.support,∑v∈b.support,∑w∈c.support,(a u*b v*c w)*(harmonic u.val s^(k+r)*harmonic v.val s^(k+q)*harmonic w.val s^(q+r)):=by
  simp_rw [angularSum_eval,sum_mul,mul_sum]
  apply sum_congr rfl;intro u hu
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro w hw;ring
 simp_rw [E]
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>integrable_finsetSum _ (fun w _=>(I u v w).const_mul _)))]
 simp_rw [integral_finsetSum _ (fun v _=>integrable_finsetSum _ (fun w _=>(I _ v w).const_mul _)),integral_finsetSum _ (fun w _=>(I _ _ w).const_mul _),integral_const_mul]
 unfold packetThree
 simp_rw [Finset.mul_sum]
 apply sum_congr rfl;intro u hu;apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro w hw
 have Q:=genuine_local_angular u.val v.val w.val u.property v.property w.property k q r S₀ F G HS HF
 linear_combination (a u*b v*c w)*Q

/-- Actual three-point maps on arbitrary harmonic charge packets,
with finite-color single-particle monic states on each vertex. Their
angular form descends from the original weighted field measurement,
not from fitting a geometric trilinear coefficient. The all-bridge
finite-N color coefficient remains the actual independent `multiJoinedWick`.
-/
theorem finite_primitive_angular(k q r i j l:ℕ)(ha:i+2=k+r)(hb:j+2=k+q)(hc:l+2=q+r)(A:S5Spectral.Harmonic i)(B:S5Spectral.Harmonic j)(C':S5Spectral.Harmonic l):
 let S₀:=SingleParticle.projectedSingle N (i+2)
 let F:=SingleParticle.projectedSingle N (j+2)
 let G:=SingleParticle.projectedSingle N (l+2)
 (sphereTriple k q r:ℂ)*packetThree k S₀ F G (rep i A) (rep j B) (rep l C')=
 multiJoinedWick k S₀ F G*(∫s:S,eval (real6 s) A.val.val*eval (real6 s) B.val.val*eval (real6 s) C'.val.val ∂angular):=by
 dsimp only
 have HS:=SingleParticle.projected_homogeneous N (i+2)
 have HF:=SingleParticle.projected_homogeneous N (j+2)
 rw [ha] at HS;rw [hb] at HF
 have E:=full_packets_local k q r _ _ (SingleParticle.projectedSingle N (l+2)) HS HF (rep i A) (rep j B) (rep l C')
 rw [←ha,←hb,←hc,rep_read,rep_read,rep_read] at E;exact E

#print axioms genuine_local_angular
#print axioms finite_primitive_angular
end AdS5CFT4.Protected.ThreeEdgeAngular
