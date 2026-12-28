import AdS5CFT4.Moduli.D3CoulombTomography
import AdS5CFT4.Moduli.D3MeasuredExterior

/-! An observer need not receive brane positions or a multipole list.
Even if the observation radius beyond which two warp factors agree
depends on the direction on S⁵, the exterior field recovers the actual
physical gauge orbit, including repeated eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open Filter Finset
open scoped Topology BigOperators
theorem unique_coeffs {A B:ℕ→ℂ}{F G:ℝ→ℂ}
    (lA:∀k,Tendsto (measured F A k) atTop (𝓝 (A k)))
    (lB:∀k,Tendsto (measured G B k) atTop (𝓝 (B k)))
    (same:F=ᶠ[atTop]G):∀k,A k=B k :=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have e:measured F A k=ᶠ[atTop]measured G B k:=by
      filter_upwards [same] with R hr
      unfold measured;rw [hr];congr 2
      exact Finset.sum_congr rfl fun j hj↦congrArg (·*weight R j) (ih j (mem_range.mp hj))
    exact tendsto_nhds_unique (lA k) ((lB k).congr' e.symm)

def exteriorWarp {N:ℕ}(h gs α:ℝ)(x:Positions N)(o:FiveSphere)(R:ℝ):ℝ:=
  multiWarp h (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) (R • (o:D3Transverse))
theorem equivalent_far_field {N:ℕ}{g gs α:ℝ}(h:ℝ)(hg:g≠0)(hs:0<gs)(ha:0<α)
    {X Y:Scalars N}{x y:Positions N}(hX:HermitianScalars X)(hY:HermitianScalars Y)
    (vX:scalarPotential g X=0)(vY:scalarPotential g Y=0)
    (dx:GaugeEquivalent X (diagonalScalars x))(dy:GaugeEquivalent Y (diagonalScalars y)):
    GaugeEquivalent X Y ↔ ∀o:FiveSphere,exteriorWarp h gs α x o=ᶠ[atTop] exteriorWarp h gs α y o :=by
  constructor
  · intro eq o
    obtain ⟨σ,hp⟩:=(ordered_positions_gauge_iff x y).mp (dx.symm.trans (eq.trans dy))
    apply Filter.Eventually.of_forall; intro R
    let f(u:RealSix):ℝ:=d3Charge gs α 1/‖R • (o:D3Transverse)-branePosition α u‖^4
    change h+∑a,f (x a)=h+∑a,f (y a)
    rw [←Equiv.sum_comp σ (fun a↦f (x a))];simp_rw [hp]
  · intro field
    apply (angles_determine hg hs ha hX hY vX vY dx dy).mpr
    intro k _ o
    let Q:=fun _:Fin N↦d3Charge gs α 1
    let P (s:Positions N):Fin N→D3Transverse:=fun a↦branePosition α (s a)
    have normed:measuredWarp h (P x) Q o=ᶠ[atTop]measuredWarp h (P y) Q o:=by
      filter_upwards [field o] with R eq
      exact congrArg (fun w:ℝ↦((R^4*(w-h):ℝ):ℂ)) eq
    exact unique_coeffs (from_actual_exterior h (P x) Q o) (from_actual_exterior h (P y) Q o) normed k

#print axioms equivalent_far_field
end AdS5CFT4.Moduli.Multipoles.Tomography
