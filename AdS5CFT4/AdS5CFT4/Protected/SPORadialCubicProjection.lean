import AdS5CFT4.Protected.SPORadialBessel
/-! Each normalized radial multiparticle direction gives a real
projection of the incoming two-particle state and measures an
actual nonextremal Gaussian three-point bridge. Only supported
harmonic SPOs (t≥3) are used; T₂ itself is not harmonic. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge.RadialTower
open MvPolynomial Finset Complex
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous projected_center_ground projected_lap_ground)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR inner_scalarL)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def radialState(N t k:ℕ):P N:=tower k (projectedSingle N t)
def radialNorm(N t k:ℕ):ℝ:=realWeight N t k*monicNorm N t
def radialUnit(N t k:ℕ):P N:=C (((Real.sqrt (radialNorm N t k))⁻¹:ℝ):ℂ)*radialState N t k
def reducedBridgeSq(N s p t k:ℕ):ℝ:=‖multiJoinedWick k (projectedSingle N s) (projectedSingle N p) (projectedSingle N t)‖^2/
 (monicNorm N s*monicNorm N p*monicNorm N t)

lemma radialNorm_pos{t:ℕ}(ht:3≤t)(hN:t≤N)(k:ℕ):0<radialNorm N t k:=
 mul_pos (realWeight_pos (by omega) t k) (monicNorm_positive (by omega) hN)

lemma radial_state_norm{t:ℕ}(ht:3≤t)(hN:t≤N)(k:ℕ):
 Gaussian.inner (radialState N t k) (radialState N t k)=(radialNorm N t k:ℂ):=by
 unfold radialState radialNorm
 rw [actual_radial_equal_Gram (by omega) _ _ (projected_homogeneous N t)
   (projected_center_ground hN (by omega)) (projected_lap_ground hN ht),weight_read,
   ←measured_sq_real (projectedSingle N t)]
 simp [monicNorm]

theorem normalized_radial_unit{t:ℕ}(ht:3≤t)(hN:t≤N)(k:ℕ):
 Gaussian.inner (radialUnit N t k) (radialUnit N t k)=1:=by
 have H:=radialNorm_pos ht hN k
 unfold radialUnit
 rw [inner_scalarL,inner_scalarR,radial_state_norm ht hN k,Complex.conj_ofReal]
 norm_cast
 field_simp [(Real.sqrt_pos.mpr H).ne']
 rw [Real.sq_sqrt H.le]

theorem normalized_radial_orth{t u k l:ℕ}(ht:3≤t)(hu:3≤u)(hN:t≤N)(hM:u≤N)(hne:k≠l):
 Gaussian.inner (radialUnit N t k) (radialUnit N u l)=0:=by
 unfold radialUnit radialState
 rw [inner_scalarL,inner_scalarR,actual_radial_orthogonal (by omega) _ _
   (projected_homogeneous N t) (projected_homogeneous N u)
   (projected_center_ground hN (by omega)) (projected_center_ground hM (by omega))
   (projected_lap_ground hN ht) (projected_lap_ground hM hu) _ _ hne,mul_zero,mul_zero]

lemma original_projection_square{t s p:ℕ}(ht:3≤t)(hs:3≤s)(hp:3≤p)
 (Nt:t≤N)(Ns:s≤N)(Np:p≤N)(k:ℕ):
 ‖Gaussian.inner (radialUnit N t k) (projectedSingle N s*projectedSingle N p)‖^2=
 ((2:ℝ)^k*(k.factorial:ℝ))^2*‖multiJoinedWick k (projectedSingle N s) (projectedSingle N p) (projectedSingle N t)‖^2/(radialNorm N t k):=by
 have H:=radialNorm_pos ht Nt k
 have L:=actual_all_bridge_SPO_gram (N:=N) k s p t hs hp (by omega) Ns Np Nt
 have den:(2:ℂ)^k*(k.factorial:ℂ)≠0:=mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k)
 have E:= (eq_div_iff den).mp L
 rw [←inner_conj,radialUnit,inner_scalarR,norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
 unfold radialState tower
 rw [←E,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
 rw [mul_pow,mul_pow,mul_pow]
 have S: (Real.sqrt (radialNorm N t k))^2=radialNorm N t k:=Real.sq_sqrt H.le
 rw [inv_pow,S]
 ring

def poch(d t:ℝ)(k:ℕ):ℝ:=∏i∈range k,(d/2+t+i)

theorem physical_projection_read{t s p:ℕ}(ht:3≤t)(hs:3≤s)(hp:3≤p)
 (Nt:t≤N)(Ns:s≤N)(Np:p≤N)(k:ℕ):
 ‖Gaussian.inner (radialUnit N t k) (projectedSingle N s*projectedSingle N p)‖^2/
 (monicNorm N s*monicNorm N p)=
 (k.factorial:ℝ)/poch ((N:ℝ)^2-1) t k*reducedBridgeSq N s p t k:=by
 rw [original_projection_square ht hs hp Nt Ns Np k]
 unfold radialNorm reducedBridgeSq
 rw [weight_closed]
 have H:0<poch ((N:ℝ)^2-1) t k:=by
  unfold poch
  have A:0<(N:ℝ)^2-1:=by nlinarith [show (3:ℝ)≤N by exact_mod_cast (show 3≤N by omega)]
  exact prod_pos (fun i _=>by positivity)
 have K:0<(k.factorial:ℝ):=by positivity
 change _=((k.factorial:ℝ)/poch ((N:ℝ)^2-1) t k)*_
 have S:0<monicNorm N s:=monicNorm_positive (by omega) Ns
 have P:0<monicNorm N p:=monicNorm_positive (by omega) Np
 have T:0<monicNorm N t:=monicNorm_positive (by omega) Nt
 rw [show (∏i∈range k,(((N:ℝ)^2-1)/2+t+i))=poch ((N:ℝ)^2-1) t k by rfl]
 rw [mul_pow,←pow_mul,show k*2=2*k by omega,pow_mul]
 norm_num
 field_simp [S.ne',P.ne',T.ne',H.ne',K.ne']

#print axioms normalized_radial_unit
#print axioms normalized_radial_orth
#print axioms physical_projection_read
end AdS5CFT4.Protected.OneBridge.RadialTower
