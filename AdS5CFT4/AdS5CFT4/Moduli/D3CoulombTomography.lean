import AdS5CFT4.Moduli.D3FiniteNullProbes
import AdS5CFT4.Moduli.D3RealMomentProfiles

/-! A finite inverse dictionary between the **actual** real S⁵ exterior
multipoles of classical multi-D3 solutions and the physical U(N)
six-scalar gauge orbits. Elementary equal D3 charges; coincident branes
are allowed. The probes describe vacua, not the interacting operator
algebra or renormalized supergravity one-point functions. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open scoped BigOperators
variable {N:ℕ} {X Y:Scalars N} {x y:Positions N}
theorem traces_determine {g:ℝ} (hg:g≠0) (hX:HermitianScalars X)(hY:HermitianScalars Y)
    (vX:scalarPotential g X=0)(vY:scalarPotential g Y=0):
    GaugeEquivalent X Y ↔
      ∀t:ℕ,t≤4*N→∀k<2*N,vev (curve t) X k=vev (curve t) Y k :=by
  constructor
  · exact fun eq t _ k _↦gauge_vev eq _ _
  · intro data
    obtain ⟨x,dx⟩:=scalarVacuum_diagonalizable hX hg vX
    obtain ⟨y,dy⟩:=scalarVacuum_diagonalizable hY hg vY
    apply dx.trans; refine GaugeEquivalent.trans ((ordered_positions_gauge_iff x y).mpr ?_) dy.symm
    apply grid_separates; intro t ht k hk
    simpa [gauge_vev dx,gauge_vev dy,diagonal_vev] using data t ht k hk

def bulkMoment (gs α:ℝ)(x:Positions N)(q:Polar)(k:ℕ):ℂ :=
  moment (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) q k
theorem reindex {x y:Positions N} (gs α:ℝ)(σ:Equiv.Perm (Fin N))(h:∀a,x (σ a)=y a)
    (q:Polar)(k:ℕ):bulkMoment gs α x q k=bulkMoment gs α y q k := by
  let f (u:RealSix):ℂ:=(d3Charge gs α 1:ℂ)*gegen k (dotq q (branePosition α u))
    (qsq q*(‖branePosition α u‖^2:ℝ))
  change ∑a,f (x a)=∑a,f (y a)
  calc
    _ = ∑a,f (x (σ a)) :=(Equiv.sum_comp σ (fun a↦f (x a))).symm
    _ = _ := by simp_rw [h]

theorem scale_nonzero {gs α:ℝ} (hs:0<gs)(ha:0<α)(k:ℕ):
    (d3Charge gs α 1:ℂ)*(k+1:ℂ)*(2*(stringScale α:ℂ))^k ≠ 0 :=by
  have hQ:(d3Charge gs α 1:ℂ)≠0:=by exact_mod_cast (d3Charge_positive hs ha (by decide :0<1)).ne'
  have hS:(stringScale α:ℂ)≠0:=by exact_mod_cast (stringScale_pos ha).ne'
  have hK:(k+1:ℂ)≠0:=by exact_mod_cast (by omega : k+1≠0)
  exact mul_ne_zero (mul_ne_zero hQ hK) (pow_ne_zero _ (mul_ne_zero (by norm_num) hS))

theorem angles_determine {g gs α:ℝ}(hg:g≠0)(hs:0<gs)(ha:0<α)
    (hX:HermitianScalars X)(hY:HermitianScalars Y)(vX:scalarPotential g X=0)(vY:scalarPotential g Y=0)
    (dx:GaugeEquivalent X (diagonalScalars x))(dy:GaugeEquivalent Y (diagonalScalars y)):
    GaugeEquivalent X Y ↔ ∀k<2*N,∀o:FiveSphere,
      bulkMoment gs α x (realDirection o) k=bulkMoment gs α y (realDirection o) k :=by
  constructor
  · intro gauge k _ o
    obtain ⟨σ,h⟩:=(ordered_positions_gauge_iff x y).mp (dx.symm.trans (gauge.trans dy))
    exact reindex gs α σ h _ _
  · intro obs
    apply (traces_determine hg hX hY vX vY).mpr
    intro t _ k hk
    have e:=Angular.continue_from_angles _ _ _ _ k (obs k hk) (curve t)
    rw [finite_N_harmonic_trace gs α _ (curve_null _) k X x dx,
        finite_N_harmonic_trace gs α _ (curve_null _) k Y y dy] at e
    exact mul_left_cancel₀ (scale_nonzero hs ha k) e

#print axioms traces_determine
#print axioms angles_determine
end AdS5CFT4.Moduli.Multipoles.Tomography
