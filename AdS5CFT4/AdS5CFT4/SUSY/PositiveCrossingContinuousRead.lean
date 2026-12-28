import AdS5CFT4.SUSY.PositiveCrossingRadialTail

/-! A controlled finite-coupling continuity criterion.
The high-energy tail is uniformly small by actual crossing,
even for varying finite-coupling spectra. The separate
physical low-energy-label continuity/tightness hypotheses
are explicit: no existence of such labels or global
nonperturbative operator families is inferred from crossing alone. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter Finset Set
open scoped Topology Classical

def longRead {ι:Type*}(d:ι→Datum)(r:ℝ):ℝ:=∑'p,radialCell d r p

lemma finite_head_decomposition {ι:Type*}(d:ι→Datum){c r B:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (hr:0<r)(H:r<highR)(F:Finset (ι×ℕ))
    (cut:∀p,p∉F→B≤cellEnergy d p):
    0≤longRead d r-∑p∈F,radialCell d r p ∧
      longRead d r-∑p∈F,radialCell d r p≤8*(r/highR)^B:=by
  let small(p:ι×ℕ):ℝ:=if p∈F then radialCell d r p else 0
  let large:=omittedCells d r (fun p=>p∉F)
  have T:=actual_omitted_bound d hc cross hr H (fun p=>p∉F) cut
  have P:HasSum small (∑p∈F,radialCell d r p):=by
    have S:HasSum small (∑p∈F,small p):=
      hasSum_sum_of_ne_finset_zero (fun i hi=>by simp [small,hi])
    simpa [small,Finset.sum_ite_mem] using S
  have E:HasSum (radialCell d r) ((∑p∈F,radialCell d r p)+∑'p,large p):=by
    apply (P.add T.1.hasSum).congr_fun
    intro p
    by_cases J:p∈F <;>simp [small,large,omittedCells,J]
  unfold longRead
  rw [E.tsum_eq,add_sub_cancel_left]
  exact ⟨tsum_nonneg (fun p=>by unfold large omittedCells;split_ifs <;>first|exact cell_nonneg d hr.le p|norm_num),T.2⟩

theorem actual_long_continuousAt {X ι:Type*}[TopologicalSpace X]
    (d:X→ι→Datum)(c:X→ℝ)(x0:X){r:ℝ}(hr:0<r)(H:r<highR)
    (hc:∀x,3/4<c x)
    (cross:∀x,HasSum (fun j=>weight (d x j)*kernel (d x j).gLow (d x j).gHigh) (S2 (c x)))
    (cellcont:∀p,ContinuousAt (fun x=>radialCell (d x) r p) x0)
    (localcut:∀B:ℝ,∃F:Finset (ι×ℕ),∀ᶠ x in 𝓝 x0,∀p,p∉F→B≤cellEnergy (d x) p):
    ContinuousAt (fun x=>longRead (d x) r) x0:=by
  apply Metric.continuousAt_iff'.2
  intro ε hp
  obtain ⟨B,hB⟩:=uniform_cutoff hr H (show 0<ε/3 by linarith)
  obtain ⟨F,Q⟩:=localcut B
  have A:=finite_head_decomposition (d x0) (hc x0) (cross x0) hr H F Q.self_of_nhds
  have C:ContinuousAt (fun x=>∑p∈F,radialCell (d x) r p) x0:=by
    clear Q A
    induction F using Finset.induction_on with
    | empty=>simp only [sum_empty];exact continuousAt_const
    | insert p S hp IH=>
      simp only [sum_insert hp]
      exact (cellcont p).add IH
  have R:=Metric.continuousAt_iff'.1 C (ε/3) (by positivity)
  filter_upwards [Q,R] with x Hx Hy
  have M:=finite_head_decomposition (d x) (hc x) (cross x) hr H F Hx
  have J:=hB B le_rfl
  rw [Real.dist_eq] at Hy ⊢
  rw [abs_lt] at Hy ⊢
  constructor <;>linarith [A.1,A.2,M.1,M.2,Hy.1,Hy.2]

#print axioms finite_head_decomposition
#print axioms actual_long_continuousAt
end AdS5CFT4.SUSY.PositiveCrossing
