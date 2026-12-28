import AdS5CFT4.SUSY.PositiveCrossingContinuousRead

/-! Resolve the positive-cell sum into the original long
superconformal block expansion and give the literal two
cutoffs: primary dimension and descendant level. The common
Ward prefactor u^(-2) is restored only at fixed separated
nonzero u; it is not included in the ordinary radial sum. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter
open scoped Topology Classical

theorem actual_long_sum_read {ι:Type*}(d:ι→Datum){c r:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (hr:0<r)(H:r<highR)(g:ι→ℝ)
    (read:∀ i,HasSum (fun k:ℕ=>(d i).radial.coeff k*r^((d i).dim+4+(k:ℝ))) (g i)):
    longRead d r=∑'i,weight (d i)*g i:=by
  have S:=actual_cells_summable d hc cross hr H
  have A(i:ι):HasSum (fun k:ℕ=>radialCell d r (i,k)) (weight (d i)*g i):=by
    convert (read i).mul_left (weight (d i)) using 1
    funext k
    unfold radialCell cellEnergy
    ring
  unfold longRead
  rw [S.tsum_prod' (fun i=>(A i).summable)]
  simp only [(A _).tsum_eq]

theorem actual_dim_level_tail {ι:Type*}(d:ι→Datum){c r D:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (hr:0<r)(H:r<highR)(M:ℕ):
    (∑' p,omittedCells d r (fun p=>D≤(d p.1).dim ∨ M≤p.2) p)≤
      8*(r/highR)^(min (D+4) (6+(M:ℝ))):=by
  apply (actual_omitted_bound d hc cross hr H (fun p=>D≤(d p.1).dim ∨ M≤p.2) ?_).2
  intro p P
  rcases P with P|P
  · apply (min_le_left _ _).trans
    unfold cellEnergy
    linarith [show 0≤(p.2:ℝ) by positivity]
  · apply (min_le_right _ _).trans
    unfold cellEnergy
    have Q:(M:ℝ)≤(p.2:ℝ):=by exact_mod_cast P
    linarith [long_gap (d p.1)]

/-- Uniform finite-energy cutoff implies local continuity of
each weighted ordinary long sum, hence also the actual Ward
long term after restoring its fixed separated prefactor. -/
theorem actual_Ward_long_continuous {X ι:Type*}[TopologicalSpace X]
    (d:X→ι→Datum)(c:X→ℝ)(x0:X){r u:ℝ}(hr:0<r)(H:r<highR)
    (hc:∀x,3/4<c x)
    (cross:∀x,HasSum (fun j=>weight (d x j)*kernel (d x j).gLow (d x j).gHigh) (S2 (c x)))
    (cellcont:∀p,ContinuousAt (fun x=>radialCell (d x) r p) x0)
    (localcut:∀B:ℝ,∃F:Finset (ι×ℕ),∀ᶠ x in 𝓝 x0,∀p,p∉F→B≤cellEnergy (d x) p):
    ContinuousAt (fun x=>(u^2)⁻¹*longRead (d x) r) x0:=
  continuousAt_const.mul (actual_long_continuousAt d c x0 hr H hc cross cellcont localcut)

#print axioms actual_long_sum_read
#print axioms actual_dim_level_tail
end AdS5CFT4.SUSY.PositiveCrossing
