import AdS5CFT4.SUSY.PositiveCrossingUniformSource
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Physical positive radial-energy cells of every exchanged
long multiplet, not a numerical finite-spin truncation.
The actual crossing majorant supplies a uniform absolute
tail bound at every strictly smaller radius. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter
open scoped Topology

def cellEnergy {ι:Type*}(d:ι→Datum)(p:ι×ℕ):ℝ:=(d p.1).dim+4+(p.2:ℝ)
def radialCell {ι:Type*}(d:ι→Datum)(r:ℝ)(p:ι×ℕ):ℝ:=
  weight (d p.1)*(d p.1).radial.coeff p.2*r^(cellEnergy d p)

lemma cell_nonneg {ι:Type*}(d:ι→Datum){r:ℝ}(hr:0≤r)(p:ι×ℕ):
    0≤radialCell d r p:=
  mul_nonneg (mul_nonneg (weight_nonneg _) ((d p.1).radial.nonneg _)) (rpow_nonneg hr _)

lemma actual_reference_fiber {ι:Type*}(d:ι→Datum)(i:ι):
    HasSum (fun k:ℕ=>radialCell d highR (i,k)) (weight (d i)*(d i).gHigh):=by
  convert ((d i).radial.high_sum.mul_left (weight (d i))) using 1
  funext k
  unfold radialCell cellEnergy
  ring

theorem actual_reference_cells {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c)):
    Summable (radialCell d highR) ∧ (∑'p,radialCell d highR p)<8:=by
  have A:=uniform_high_bound d hc cross
  have B:Summable (radialCell d highR):=by
    apply (summable_prod_of_nonneg (fun p=>cell_nonneg d high_pos.le p)).2
    exact ⟨fun i=>(actual_reference_fiber d i).summable,
      A.1.congr (fun i=>(actual_reference_fiber d i).tsum_eq.symm)⟩
  refine ⟨B,?_⟩
  rw [B.tsum_prod' (fun i=>(actual_reference_fiber d i).summable)]
  simpa only [(actual_reference_fiber d _).tsum_eq] using A.2

lemma actual_cell_scaling {ι:Type*}(d:ι→Datum){r:ℝ}(hr:0<r)(p:ι×ℕ):
    radialCell d r p=(r/highR)^(cellEnergy d p)*radialCell d highR p:=by
  unfold radialCell
  rw [div_rpow hr.le high_pos.le]
  field_simp [(rpow_pos_of_pos high_pos _).ne']

lemma energy_ge_six {ι:Type*}(d:ι→Datum)(p:ι×ℕ):6≤cellEnergy d p:=by
  unfold cellEnergy
  linarith [long_gap (d p.1),(show 0≤(p.2:ℝ) by positivity)]

theorem actual_cells_summable {ι:Type*}(d:ι→Datum){c r:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (hr:0<r)(H:r<highR):Summable (radialCell d r):=by
  have Q:0<r/highR:=div_pos hr high_pos
  have P:r/highR≤1:=(div_le_one high_pos).2 H.le
  have N(p:ι×ℕ):0≤radialCell d r p:=cell_nonneg d hr.le p
  have W(p:ι×ℕ):radialCell d r p≤radialCell d highR p:=by
    rw [actual_cell_scaling d hr]
    have M: (r/highR)^(cellEnergy d p)≤1:=by
      simpa using rpow_le_rpow_of_exponent_ge Q P
        (show 0≤cellEnergy d p by linarith [energy_ge_six d p])
    exact mul_le_of_le_one_left (cell_nonneg d high_pos.le p) M
  exact Summable.of_nonneg_of_le N W (actual_reference_cells d hc cross).1

/-- Selection may be by omitted primary dimension, spin,
descendant level or any actual omitted set. The comparison
only requires a lower bound on its physical shifted energy. -/
def omittedCells {ι:Type*}(d:ι→Datum)(r:ℝ)(S:ι×ℕ→Prop)[DecidablePred S](p:ι×ℕ):ℝ:=
  if S p then radialCell d r p else 0

theorem actual_omitted_bound {ι:Type*}(d:ι→Datum){c r B:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (hr:0<r)(H:r<highR)(S:ι×ℕ→Prop)[DecidablePred S]
    (E:∀p,S p→B≤cellEnergy d p):
    Summable (omittedCells d r S) ∧
      (∑' p,omittedCells d r S p)≤8*(r/highR)^B:=by
  have Q:0<r/highR:=div_pos hr high_pos
  have P:r/highR≤1:=(div_le_one high_pos).2 H.le
  have N(p:ι×ℕ):0≤omittedCells d r S p:=by unfold omittedCells;split_ifs <;>first|exact cell_nonneg d hr.le p|norm_num
  have M(p:ι×ℕ):omittedCells d r S p≤(r/highR)^B*radialCell d highR p:=by
    unfold omittedCells
    by_cases W:S p
    · rw [if_pos W,actual_cell_scaling d hr]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge Q P (E p W))
        (cell_nonneg d high_pos.le p)
    · rw [if_neg W]
      exact mul_nonneg (rpow_nonneg Q.le _) (cell_nonneg d high_pos.le p)
  have R:=actual_reference_cells d hc cross
  have T:=R.1.hasSum.mul_left ((r/highR)^B)
  have U:=Summable.of_nonneg_of_le N M T.summable
  refine ⟨U,?_⟩
  calc
    _≤(r/highR)^B*(∑'p,radialCell d highR p):=by
      rw [←T.tsum_eq]
      exact U.tsum_le_tsum M T.summable
    _≤_:=by rw [mul_comm 8];exact mul_le_mul_of_nonneg_left R.2.le (rpow_nonneg Q.le _)

/-- There is one cutoff for every desired error, simultaneously
for every central charge in the stated interacting range and
every spectrum satisfying the same exact crossing input. -/
theorem uniform_cutoff {r:ℝ}(hr:0<r)(H:r<highR){ε:ℝ}(E:0<ε):
    ∃B:ℝ,∀D:ℝ,B≤D→8*(r/highR)^D<ε:=by
  have Q:0<r/highR:=div_pos hr high_pos
  have P:r/highR<1:=(div_lt_one high_pos).2 H
  have T: Tendsto (fun D:ℝ=>8*(r/highR)^D) atTop (𝓝 0):=by
    simpa using (tendsto_rpow_atTop_of_base_lt_one (r/highR) (by linarith) P).const_mul 8
  exact eventually_atTop.1 (T.eventually (Iio_mem_nhds E))

#print axioms actual_reference_cells
#print axioms actual_omitted_bound
#print axioms uniform_cutoff
end AdS5CFT4.SUSY.PositiveCrossing
