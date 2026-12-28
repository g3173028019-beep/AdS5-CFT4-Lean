import AdS5CFT4.Perturbative.NearBMNLSZKinematics
/-! # Actual bosonic tree T-matrix in the near-plane-wave limit.
The polynomial vertex, flavor masks and physical LSZ factors were
independently measured above. This reproduces the selected real
SO(4)×SO(4) tensor coefficients of Eq.(4.19), with all gauge dependence
in the channel-diagonal scalar phase at this order. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open Complex Real
open AdS5CFT4.Perturbative.GiantMagnon.Fluct (omega omega_pos omega_sq shell)

def treeT (a : ℂ) (Y Z : BForm) (p q : ℝ) : ℂ :=
  (lszFactor p q:ℂ)*
    readout (sourceAction a Y Z (legs (omega p) (omega q)) (legs p q))

theorem realFlux_cast (p q : ℝ) :
    (realFlux p q:ℂ)=flux (omega p) (omega q) p q := by
  simp [realFlux,flux]

def diagonalT (a : ℂ) (p q : ℝ) : ℂ := (1-2*a)*(realFlux p q:ℂ)/2

def exchangeT (p q : ℝ) : ℂ := (p:ℂ)*q/(realFlux p q:ℂ)

def sphereIdentity (a : ℂ) (p q : ℝ) : ℂ :=
  diagonalT a p q+((p:ℂ)-q)^2/(2*(realFlux p q:ℂ))

def AdSIdentity (a : ℂ) (p q : ℝ) : ℂ :=
  diagonalT a p q-((p:ℂ)-q)^2/(2*(realFlux p q:ℂ))

theorem sphere_T (a : ℂ) (Y : BForm) (H : ∀i j,Y i j=Y j i) {p q : ℝ} (Q : q<p) :
    treeT a Y 0 p q=
    sphereIdentity a p q*Y 0 2*Y 1 3+
      exchangeT p q*(Y 0 2*Y 1 3+Y 0 3*Y 1 2-Y 0 1*Y 2 3) := by
  have D:(realFlux p q:ℂ)≠0:=by exact_mod_cast (flux_positive Q).ne'
  unfold treeT
  rw [actual_lsz_factor Q,sphere_forward a (omega p) (omega q) p q Y H (shell p) (shell q)]
  push_cast
  rw [←realFlux_cast]
  unfold sphereIdentity diagonalT exchangeT
  field_simp [D] <;>ring

theorem AdS_T (a : ℂ) (Z : BForm) (H : ∀i j,Z i j=Z j i) {p q : ℝ} (Q : q<p) :
    treeT a 0 Z p q=
    AdSIdentity a p q*Z 0 2*Z 1 3-
      exchangeT p q*(Z 0 2*Z 1 3+Z 0 3*Z 1 2-Z 0 1*Z 2 3) := by
  have D:(realFlux p q:ℂ)≠0:=by exact_mod_cast (flux_positive Q).ne'
  unfold treeT
  rw [actual_lsz_factor Q,AdS_forward a (omega p) (omega q) p q Z H (shell p) (shell q)]
  push_cast
  rw [←realFlux_cast]
  unfold AdSIdentity diagonalT exchangeT
  field_simp [D] <;>ring

def mixedT (m : Fin 4→Bool) (G : BForm) (a : ℂ) (p q : ℝ) : ℂ :=
  (lszFactor p q:ℂ)*readout (mixedAction m G a (omega p) (omega q) p q)

theorem mixed_transmission_T (a : ℂ) (G : BForm) (H : ∀i j,G i j=G j i) {p q : ℝ} (Q : q<p) :
    mixedT transmit G a p q=
      (diagonalT a p q+((p:ℂ)^2-q^2)/(2*(realFlux p q:ℂ)))*G 0 2*G 1 3 := by
  have D:(realFlux p q:ℂ)≠0:=by exact_mod_cast (flux_positive Q).ne'
  unfold mixedT
  rw [actual_lsz_factor Q,mixed_transmission a (omega p) (omega q) p q G H (shell p) (shell q)]
  push_cast
  rw [←realFlux_cast]
  unfold diagonalT
  field_simp [D] <;>ring

theorem mixed_reflection_T (a : ℂ) (G : BForm) (H : ∀i j,G i j=G j i) (p q : ℝ) :
    mixedT reflected G a p q=0 := by
  unfold mixedT
  rw [mixed_reflection_zero a (omega p) (omega q) p q G H (shell p) (shell q)]
  ring

theorem pair_conversion_T (a : ℂ) (G : BForm) (H : ∀i j,G i j=G j i) (p q : ℝ) :
    mixedT convertPair G a p q=0 := by
  unfold mixedT
  rw [pair_conversion_zero a (omega p) (omega q) p q G H (shell p) (shell q)]
  ring

theorem sphere_gauge_shift (a b : ℂ) (Y : BForm) (H : ∀i j,Y i j=Y j i) {p q : ℝ} (Q : q<p) :
    treeT a Y 0 p q-treeT b Y 0 p q=(b-a)*(realFlux p q:ℂ)*Y 0 2*Y 1 3 := by
  rw [sphere_T a Y H Q,sphere_T b Y H Q]
  unfold sphereIdentity diagonalT
  ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.sphere_T
#print axioms AdS5CFT4.Perturbative.NearBMN.AdS_T
#print axioms AdS5CFT4.Perturbative.NearBMN.mixed_transmission_T
#print axioms AdS5CFT4.Perturbative.NearBMN.sphere_gauge_shift
