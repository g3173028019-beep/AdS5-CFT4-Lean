import AdS5CFT4.Protected.SPORadialCubicProjection
import AdS5CFT4.Protected.SingleBridgeAllSPO
/-! The first radial mixing direction in the true finite-color
two-SPO product is universal. Its projection coefficient is
independent of the complicated exact monic norm of the target. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge.RadialTower
open MvPolynomial Finset Complex
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.SingleParticle (projectedSingle)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma first_bridge_binding (S F G:P N):multiJoinedWick 1 S F G=joinedWick S F G:=by
 rw [actual_ordered_gaussian_join,ordered_cross_one,actual_joined_Wick,Nat.factorial_one,Nat.cast_one,div_one]

theorem actual_first_overlap {s p:ℕ}(hs:3≤s)(hp:3≤p)(hN:s+p-2≤N):
 Gaussian.inner (projectedSingle N s*projectedSingle N p) (radialState N (s+p-2) 1)=
 2*(s:ℂ)*(p:ℂ)*(monicNorm N (s+p-2):ℂ):=by
 have A:=actual_all_bridge_SPO_gram (N:=N) 1 s p (s+p-2) hs hp (by omega) (by omega) (by omega) hN
 rw [first_bridge_binding,actual_all_single_bridge_SPO (by omega) (by omega) hN,←measured_sq_real] at A
 change (s:ℂ)*(p:ℂ)*(monicNorm N (s+p-2):ℂ)=_ at A
 simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one] at A
 have L:Gaussian.inner (projectedSingle N s*projectedSingle N p) (tTrace N 2*projectedSingle N (s+p-2))=
   ((s:ℂ)*(p:ℂ)*(monicNorm N (s+p-2):ℂ))*2:=by
   exact ((eq_div_iff (show (2:ℂ)≠0 by norm_num)).mp A).symm
 unfold radialState tower
 rw [pow_one,L]
 norm_num
 <;> ring

theorem actual_first_radial_projection {s p:ℕ}(hs:3≤s)(hp:3≤p)(hN:s+p-2≤N):
 let t:=s+p-2
 let V:=radialState N t 1
 let H:=projectedSingle N s*projectedSingle N p
 Gaussian.inner V (H-C ((s:ℂ)*(p:ℂ)/((N:ℂ)^2-1+2*(t:ℂ)))*V)=0:=by
 dsimp only
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,
   ←inner_conj (projectedSingle N s*projectedSingle N p),actual_first_overlap hs hp hN,
   radial_state_norm (by omega) hN 1]
 unfold radialNorm realWeight realFactor
 simp only [prod_range_succ,prod_range_zero,one_mul,Nat.cast_zero,add_zero,
   Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_natCast,
   Complex.ofReal_ofNat,Complex.ofReal_one,map_mul,map_natCast,Complex.conj_ofReal,map_ofNat]
 have A:0<(N:ℝ)^2-1+2*((s+p-2:ℕ):ℝ):=by nlinarith [show (3:ℝ)≤N by exact_mod_cast (show 3≤N by omega)]
 have B:((N:ℂ)^2-1+2*((s+p-2:ℕ):ℂ))≠0:=by exact_mod_cast A.ne'
 field_simp [B]
 norm_num
 <;> ring

#print axioms actual_first_overlap
#print axioms actual_first_radial_projection
end AdS5CFT4.Protected.OneBridge.RadialTower
