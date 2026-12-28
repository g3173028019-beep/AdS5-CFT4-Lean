import AdS5CFT4.Protected.SPORadialCubicProjection
/-! A true finite-rank bound on simultaneous all-bridge normalized
three-point coefficients into selected harmonic SPO levels.
The right side is the original incoming two-particle Gaussian norm,
not a generalized-free diagonal approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge.RadialTower
open MvPolynomial Finset Complex
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.SingleParticle (projectedSingle)
open scoped Classical
variable {N:ℕ}

theorem physical_radial_bessel {s p:ℕ}(hs:3≤s)(hp:3≤p)(Ns:s≤N)(Np:p≤N)
 (J:Finset ℕ)(t:ℕ→ℕ)(hT:∀k∈J,3≤t k)(hN:∀k∈J,t k≤N)
 (charge:∀k∈J,s+p=t k+2*k)(bridge:∀k∈J,k≤min s p):
 (∑k∈J,(k.factorial:ℝ)/poch ((N:ℝ)^2-1) (t k) k*reducedBridgeSq N s p (t k) k)≤
 (Gaussian.inner (projectedSingle N s*projectedSingle N p) (projectedSingle N s*projectedSingle N p)).re/
 (monicNorm N s*monicNorm N p):=by
 let U:=fun k=>radialUnit N (t k) k
 let H:=projectedSingle N s*projectedSingle N p
 have orth:∀i∈J,∀j∈J,Gaussian.inner (U i) (U j)=if i=j then 1 else 0:=by
   intro i hi j hj
   by_cases e:i=j
   · subst j;rw [if_pos rfl]
     exact normalized_radial_unit (hT i hi) (hN i hi) i
   · rw [if_neg e]
     exact normalized_radial_orth (hT i hi) (hT j hj) (hN i hi) (hN j hj) e
 have B:=measured_Bessel J U H orth
 have pos:0<monicNorm N s*monicNorm N p:=
   mul_pos (monicNorm_positive (by omega) Ns) (monicNorm_positive (by omega) Np)
 have E:=div_le_div_of_nonneg_right B pos.le
 rw [sum_div] at E
 calc _=∑k∈J,‖Gaussian.inner (U k) H‖^2/(monicNorm N s*monicNorm N p):=by
       apply sum_congr rfl
       intro k hk
       exact (physical_projection_read (hT k hk) hs hp (hN k hk) Ns Np k).symm
      _≤_:=E

#print axioms physical_radial_bessel
end AdS5CFT4.Protected.OneBridge.RadialTower
