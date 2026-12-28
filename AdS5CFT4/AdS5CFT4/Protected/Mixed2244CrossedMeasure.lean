import AdS5CFT4.Protected.Mixed2244GaussianSlots

/-! Actual free crossed 2244 channel. The only propagators are 14,
23 and 34, realized by independent complex adjoint matrices Y,X,Z.
The two genuine traceless degree-two insertions are integrated using
true measured creation/annihilation adjoints, and the common Z
Gaussian is then the measured Gram of the lowered long operators. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr lap centerDeriv tr_two)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def atCenter(a:Fin 3)(G:P3 N):P3 N:=∑i:Fin N,pderiv (a,(i,i)) G
def atLap(a:Fin 3)(G:P3 N):P3 N:=∑i:Fin N,∑j:Fin N,pderiv (a,(j,i)) (pderiv (a,(i,j)) G)
def atLower(a:Fin 3)(G:P3 N):P3 N:=atLap a G-C ((N:ℂ)⁻¹)*atCenter a (atCenter a G)

lemma at_center_adj(a:Fin 3)(F G:P3 N):Gaussian.inner (tag a (tr N 1)*F) G=Gaussian.inner F (atCenter a G):=by
 rw [AdS5CFT4.Protected.GiantHHL.Color.linearTrace]
 simp only [map_sum,tag_X,sum_mul,inner_sum_left,actual_adjoint,atCenter,inner_sum_right]
lemma at_lap_adj(a:Fin 3)(F G:P3 N):Gaussian.inner (tag a (tr N 2)*F) G=Gaussian.inner F (atLap a G):=by
 rw [tr_two]
 simp only [map_sum,map_mul,tag_X,sum_mul,inner_sum_left,mul_assoc,actual_adjoint,atLap,inner_sum_right]
lemma at_lower_adj(hN:0<N)(a:Fin 3)(F G:P3 N):Gaussian.inner (tag a (tTrace N 2)*F) G=Gaussian.inner F (atLower a G):=by
 rw [t2 hN,map_sub,map_mul]
 have E:tag (N:=N) a (C ((N:ℂ)⁻¹))=C ((N:ℂ)⁻¹):=by simp [tag]
 rw [E,sub_mul,Perturbative.BargmannTransport.inner_sub_left,mul_assoc,inner_scalarL,map_pow,pow_two,mul_assoc,at_center_adj,at_center_adj,at_lap_adj]
 unfold atLower
 simp only [Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,map_inv₀,map_natCast]

lemma at_center_product(a b:Fin 3)(ha:a≠2)(hab:a≠b)(H F:P N):
 atCenter a (tag b H*spread a F)=tag b H*spread a (centerDeriv F):=by
 unfold atCenter centerDeriv
 simp_rw [partial_diff a b ha hab,←mul_sum,←map_sum]
lemma at_lap_product(a b:Fin 3)(ha:a≠2)(hab:a≠b)(H F:P N):
 atLap a (tag b H*spread a F)=tag b H*spread a (lap F):=by
 unfold atLap lap
 simp_rw [partial_diff a b ha hab,←mul_sum,←map_sum]
lemma at_lower_product(a b:Fin 3)(ha:a≠2)(hab:a≠b)(H F:P N):
 atLower a (tag b H*spread a F)=tag b H*spread a (lower2 F):=by
 unfold atLower lower2
 rw [at_lap_product a b ha hab,at_center_product a b ha hab,at_center_product a b ha hab,map_sub,map_mul]
 have E:spread (N:=N) a (C ((N:ℂ)⁻¹))=C ((N:ℂ)⁻¹):=by simp [spread]
 rw [E];ring
lemma at_lower_spread(a b:Fin 3)(ha:a≠2)(hab:a≠b)(F:P N):atLower a (spread a F)=spread a (lower2 F):=by
 simpa using at_lower_product a b ha hab (1:P N) F

/-- 1=Y holomorphic short, 2=X antiholomorphic short,
3=X+Z holomorphic long, 4=Y+Z antiholomorphic long.
This is the actual product-Gaussian integral of their four
polynomial evaluations by the definition of Gaussian.inner. -/
def crossed2244(F:P N):ℂ:=Gaussian.inner (tag 0 (tTrace N 2)*spread 1 F) (tag 1 (tTrace N 2)*spread 0 F)

theorem actual_crossed2244(hN:0<N)(F:P N):crossed2244 F=Gaussian.inner (lower2 F) (lower2 F):=by
 rw [crossed2244,at_lower_adj hN,at_lower_product 0 1 (by decide) (by decide)]
 rw [←inner_conj,at_lower_adj hN,at_lower_spread 1 0 (by decide) (by decide),inner_conj,shared_flavor_pair]

theorem crossed_particle_zero(hN:0<N):crossed2244 (spo4 N)=0:=by
 rw [actual_crossed2244 hN,lower2_particle hN];simp [Gaussian.inner_coeff]

lemma centered_norm2(hN:0<N):Gaussian.inner (tTrace N 2) (tTrace N 2)=2*((N:ℂ)^2-1):=by
 change Gaussian.inner (Traceless.project N (tr N 2)) (Traceless.project N (tr N 2))=_
 rw [centered_pair hN,←show tTrace N 2=Traceless.project N (tr N 2) by rfl,t2 hN]
 rw [Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,pow_two,AdS5CFT4.Protected.GiantHHL.Color.mixed_2_11]
 change AdS5CFT4.Protected.GiantHHL.Color.traceGram N 2-((N:ℂ)⁻¹)*(2*(N:ℂ))=_
 rw [AdS5CFT4.Protected.GiantHHL.Color.norm2]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem crossed_raw_four(hN:0<N):crossed2244 (tTrace N 4)=2*((N:ℂ)^2-1)*(8*(N:ℂ)-12/N)^2:=by
 rw [actual_crossed2244 hN,lower2_raw_four hN,inner_scalarL,inner_scalarR,centered_norm2 hN]
 simp only [map_sub,map_mul,map_div₀,map_ofNat,map_natCast];ring

#print axioms actual_crossed2244
#print axioms crossed_raw_four
#print axioms crossed_particle_zero
end AdS5CFT4.Protected.OneBridge
