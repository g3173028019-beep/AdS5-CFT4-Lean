import AdS5CFT4.SUSY.PositiveCrossingBlock

/-! Selected actual finite-coupling stress-multiplet crossing
sum rule, with explicit positive functional at u=4/9,v=1/9.
The exact physical crossing, short protected contribution and
positive radial expansion of each ordinary long block are
external CFT inputs. Unlike subtracting a disconnected/free
correlator, no positivity is assumed for the short source.
No finite conformal-block truncation or numerical optimizer. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter
open scoped Topology

structure Datum where
  dim:ℝ
  spin:ℕ
  unitarity:(spin:ℝ)+2<dim
  even_spin:Even spin
  coupling:ℂ
  gLow:ℝ
  gHigh:ℝ
  radial:RadialRead (dim+4) gLow gHigh

def weight(d:Datum):ℝ:=‖d.coupling‖^2*(1/2:ℝ)^d.spin
lemma weight_nonneg(d:Datum):0≤weight d:=by unfold weight;positivity
lemma long_gap(d:Datum):6≤d.dim+4:=by linarith [d.unitarity,(show 0≤(d.spin:ℝ) by positivity)]
lemma actual_long_strict(d:Datum):0<kernel d.gLow d.gHigh:=
  (actual_strict_kernel (long_gap d) d.radial).2

/-- The genuine short source after dropping the removable
z−zbar factor in BRR Eqs.(2.32-2.34).
Slo,Shi are actual G_short at the two permuted points. -/
def shortSource(c Slo Shi:ℝ):ℝ:=(16*Slo-Shi)/81-5/27-1/(3*c)

theorem exact_short_source(c Slo Shi:ℝ):
    shortSource c Slo Shi=
      -((1/9:ℝ)^2)*Shi+((4/9:ℝ)^2)*Slo-((4/9:ℝ)^2-(1/9:ℝ)^2)-
      ((4/9:ℝ)-(1/9:ℝ))/c:=by
  unfold shortSource
  by_cases H:c=0
  · simp [H];ring
  · field_simp [H];ring

theorem positive_total_bound {ι:Type*}(d:ι→Datum)(c Slo Shi:ℝ)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (shortSource c Slo Shi)):
    0≤shortSource c Slo Shi ∧
    Summable (fun j=>weight (d j)*(d j).gHigh) ∧
    ∑'j,weight (d j)*(d j).gHigh≤80*shortSource c Slo Shi:=by
  have P(j:ι):0≤weight (d j)*kernel (d j).gLow (d j).gHigh:=
    mul_nonneg (weight_nonneg _) (actual_long_strict _).le
  have Q(j:ι):0≤weight (d j)*(d j).gHigh:=
    mul_nonneg (weight_nonneg _) (measured_high_positive (d j).radial).le
  have R(j:ι):weight (d j)*(d j).gHigh≤
      80*(weight (d j)*kernel (d j).gLow (d j).gHigh):=by
    have A: (d j).gHigh≤80*kernel (d j).gLow (d j).gHigh:=by
      linarith [(actual_strict_kernel (long_gap (d j)) (d j).radial).1]
    calc
      _≤weight (d j)*(80*kernel (d j).gLow (d j).gHigh):=mul_le_mul_of_nonneg_left A (weight_nonneg _)
      _=_:=by ring
  have S:=cross.mul_left 80
  have T:=Summable.of_nonneg_of_le Q R S.summable
  refine ⟨?_,T,?_⟩
  · rw [←cross.tsum_eq];exact tsum_nonneg P
  · rw [←S.tsum_eq];exact T.tsum_le_tsum R S.summable

theorem individual_OPE_bound {ι:Type*}(d:ι→Datum)(c Slo Shi:ℝ)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (shortSource c Slo Shi))(i:ι):
    ‖(d i).coupling‖^2≤
      80*shortSource c Slo Shi/
        ((1/2:ℝ)^(d i).spin*(d i).radial.coeff 0*highR^((d i).dim+4)):=by
  obtain ⟨_,S,T⟩:=positive_total_bound d c Slo Shi cross
  have A:=S.le_tsum i (fun j _=>mul_nonneg (weight_nonneg _) (measured_high_positive (d j).radial).le)
  have B:weight (d i)*((d i).radial.coeff 0*highR^((d i).dim+4))≤weight (d i)*(d i).gHigh:=
    mul_le_mul_of_nonneg_left (measured_high_lower (d i).radial) (weight_nonneg _)
  have D:0<(1/2:ℝ)^(d i).spin*(d i).radial.coeff 0*highR^((d i).dim+4):=
    mul_pos (mul_pos (by positivity) (d i).radial.primary) (rpow_pos_of_pos high_pos _)
  apply (le_div_iff₀ D).2
  calc
    _=weight (d i)*((d i).radial.coeff 0*highR^((d i).dim+4)):=by unfold weight;ring
    _≤_:=B.trans (A.trans T)

#print axioms exact_short_source
#print axioms positive_total_bound
#print axioms individual_OPE_bound
end AdS5CFT4.SUSY.PositiveCrossing
