import AdS5CFT4.Protected.AllBridgeGaussianTransport
import AdS5CFT4.Protected.SingleParticleQuadraticGround

/-! Arbitrary bridge-number correlators of true Laplacian-ground
half-BPS states are exactly certain higher-charge multiparticle
two-point functions, including the complete 2^k k! multiplicity.
The centered O₂ insertion is the original true traceless matrix
polynomial, with the U(1) compensation verified by the actual
Gaussian center-projection adjoint. Incoming charge two requires a
separate disconnected subtraction and is not hidden in this theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial
open AdS5CFT4.Protected.TraceSplit (tr lap centerDeriv adjoint)
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_center_ground projected_lap_ground)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

theorem iter_lap_measured(k:ℕ)(F G:P N):
 Gaussian.inner (tr N 2^k*F) G=Gaussian.inner F (iterLap k G):=by
 induction k generalizing F G with
 | zero=>simp [iterLap]
 | succ k IH=>rw [pow_succ,mul_assoc,IH,adjoint,iterLap]

lemma iter_lap_measured_right(k:ℕ)(F G:P N):
 Gaussian.inner F (tr N 2^k*G)=Gaussian.inner (iterLap k F) G:=by
 rw [←inner_conj,iter_lap_measured,inner_conj]

theorem exact_all_bridge_gram_raw(k:ℕ)(S F G:P N)(hs:lap S=0)(hf:lap F=0):
 multiJoinedWick k S F G=Gaussian.inner (S*F) (tr N 2^k*G)/((2:ℂ)^k*(k.factorial:ℂ)):=by
 rw [actual_ordered_gaussian_join,iter_lap_measured_right,iter_lap_cross k S F hs hf,inner_scalarL,map_pow,show conj (2:ℂ)=2 by exact map_ofNat (starRingEnd ℂ) 2]
 have E:(2:ℂ)^k≠0:=pow_ne_zero _ (by norm_num)
 have K:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
 field_simp [E,K]

theorem exact_all_bridge_gram_center(k:ℕ)(S F G:P N)(hs:lap S=0)(hf:lap F=0)
 (cs:centerDeriv S=0)(cf:centerDeriv F=0)(cg:centerDeriv G=0):
 multiJoinedWick k S F G=Gaussian.inner (S*F) (tTrace N 2^k*G)/((2:ℂ)^k*(k.factorial:ℂ)):=by
 rw [exact_all_bridge_gram_raw k S F G hs hf]
 have H:Traceless.project N (S*F)=S*F:=by rw [map_mul,center_ground_fixed S cs,center_ground_fixed F cf]
 calc
  _=Gaussian.inner (Traceless.project N (S*F)) (tr N 2^k*G)/_ :=by rw [H]
  _=Gaussian.inner (S*F) (Traceless.project N (tr N 2^k*G))/_ :=by rw [centered_self_adjoint]
  _=_:=by rw [map_mul,map_pow,center_ground_fixed G cg];rfl

theorem actual_all_bridge_SPO_gram(k s p t:ℕ)(hs:3≤s)(hp:3≤p)(ht:2≤t)
 (Ns:s≤N)(Np:p≤N)(Nt:t≤N):
 multiJoinedWick k (projectedSingle N s) (projectedSingle N p) (projectedSingle N t)=
 Gaussian.inner (projectedSingle N s*projectedSingle N p) (tTrace N 2^k*projectedSingle N t)/
 ((2:ℂ)^k*(k.factorial:ℂ)):=by
 exact exact_all_bridge_gram_center k _ _ _ (projected_lap_ground Ns hs) (projected_lap_ground Np hp)
  (projected_center_ground Ns (by omega)) (projected_center_ground Np (by omega)) (projected_center_ground Nt ht)

#print axioms iter_lap_measured
#print axioms exact_all_bridge_gram_raw
#print axioms exact_all_bridge_gram_center
#print axioms actual_all_bridge_SPO_gram
end AdS5CFT4.Protected.OneBridge
