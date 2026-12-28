import AdS5CFT4.SUSY.PositiveCrossingShortBounds

/-! Two actual crossed point evaluations give a coarse,
fully analytic nonperturbative all-long gap exclusion at
c=2 (physical SU(3) interacting theory). It does not
select spin zero, and is not an optimized numerical bound.
The physical positive radial expansion and exact crossing
are the same explicit inputs as in PositiveCrossingBound. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter
open scoped Topology

def midR:ℝ:=rho (3/5)
def midRatio:ℝ:=midR/highR
lemma mid_pos:0<midR:=radial_pos (by norm_num) (by norm_num)

lemma mid_bound:midR<23/102:=by
  have H:sqrt (2/5:ℝ)>79/125:=by
    have E:=sq_sqrt (by norm_num:0≤(2/5:ℝ))
    have P:=sqrt_nonneg (2/5:ℝ)
    by_contra! A
    have N:((79/125:ℝ)+sqrt (2/5))*(79/125-sqrt (2/5))≥0:=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold midR rho
  rw [show (1:ℝ)-3/5=2/5 by ring]
  apply (div_lt_iff₀ (by positivity:0<1+sqrt (2/5))).2
  linarith

lemma mid_ratio_bound:0<midRatio ∧ midRatio<169/200:=by
  refine ⟨div_pos mid_pos high_pos,?_⟩
  apply (div_lt_iff₀ high_pos).2
  linarith [mid_bound,high_bound]

lemma mid_le_high:midR≤highR:=by
  have H:midRatio<1:=mid_ratio_bound.2.trans (by norm_num)
  exact (div_lt_one high_pos).1 H |>.le

lemma refined_margin {β:ℝ}(h:11≤β):
    31/500≤(1/16:ℝ)-16*ratio^β:=by
  have P:0<ratio:=actual_ratio_bound.1
  have Q:ratio≤1:=actual_ratio_bound.2.le.trans (by norm_num)
  have T:ratio^β≤(19/50:ℝ)^11:=by
    refine (rpow_le_rpow_of_exponent_ge P Q h).trans ?_
    rw [show (11:ℝ)=(11:ℕ) by norm_num,rpow_natCast]
    exact pow_le_pow_left₀ P.le actual_ratio_bound.2.le _
  norm_num at T ⊢
  linarith

structure GapDatum extends Datum where
  gMid:ℝ
  gMidLow:ℝ
  mid_sum:HasSum (fun k:ℕ=>radial.coeff k*midR^(dim+4+(k:ℝ))) gMid
  midlow_sum:HasSum (fun k:ℕ=>radial.coeff k*(rho (2/5))^(dim+4+(k:ℝ))) gMidLow

def midKernel(d:GapDatum):ℝ:=(16/81)*d.gMid-(81/16)*d.gMidLow

lemma actual_mid_prefactors(d:GapDatum):midKernel d=
    ((2/5:ℝ)^4)/((3/5:ℝ)^4)*d.gMid-((3/5:ℝ)^4)/((2/5:ℝ)^4)*d.gMidLow:=by
  norm_num [midKernel]

lemma mid_low_nonneg(d:GapDatum):0≤d.gMidLow:=by
  rw [←d.midlow_sum.tsum_eq]
  exact tsum_nonneg (fun i=>mul_nonneg (d.radial.nonneg i)
    (rpow_nonneg (radial_pos (by norm_num) (by norm_num)).le _))

lemma actual_mid_compare(d:GapDatum)(hd:7≤d.dim):
    d.gMid≤(169/200:ℝ)^11*d.gHigh:=by
  let β:=d.dim+4
  have B:11≤β:=by dsimp [β];linarith
  have Q:midR^β=midRatio^β*highR^β:=by
    rw [midRatio,div_rpow mid_pos.le high_pos.le,
      div_mul_cancel₀ _ (rpow_pos_of_pos high_pos β).ne']
  have U:midRatio^β≤(169/200:ℝ)^11:=by
    refine (rpow_le_rpow_of_exponent_ge mid_ratio_bound.1
      (mid_ratio_bound.2.le.trans (by norm_num)) B).trans ?_
    rw [show (11:ℝ)=(11:ℕ) by norm_num,rpow_natCast]
    exact pow_le_pow_left₀ mid_ratio_bound.1.le mid_ratio_bound.2.le _
  have E(k:ℕ):d.radial.coeff k*midR^(β+(k:ℝ))≤
    (169/200:ℝ)^11*(d.radial.coeff k*highR^(β+(k:ℝ))):=by
    rw [rpow_add mid_pos,rpow_add high_pos,Q,rpow_natCast,rpow_natCast]
    have T:midR^k≤highR^k:=pow_le_pow_left₀ mid_pos.le mid_le_high k
    calc
      _≤d.radial.coeff k*(midRatio^β*highR^β)*highR^k:=by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left T (mul_nonneg (d.radial.nonneg k)
          (mul_nonneg (rpow_nonneg mid_ratio_bound.1.le _) (rpow_nonneg high_pos.le _)))
      _=midRatio^β*(d.radial.coeff k*(highR^β*highR^k)):=by ring
      _≤_:=mul_le_mul_of_nonneg_right U
        (mul_nonneg (d.radial.nonneg k) (mul_nonneg (rpow_nonneg high_pos.le _) (pow_nonneg high_pos.le _)))
  have X:=d.radial.high_sum.mul_left ((169/200:ℝ)^11)
  rw [←d.mid_sum.tsum_eq,←X.tsum_eq]
  exact d.mid_sum.summable.tsum_le_tsum E X.summable

lemma high_refined(d:GapDatum)(hd:7≤d.dim):
    (31/500:ℝ)*d.gHigh≤kernel d.gLow d.gHigh:=by
  have B:11≤d.dim+4:=by linarith
  have E:=measured_radial_ratio d.radial
  have H:=mul_le_mul_of_nonneg_right (refined_margin B) (measured_high_positive d.radial).le
  unfold kernel
  linarith

lemma gap_compare(d:GapDatum)(hd:7≤d.dim):
    midKernel d≤(8000/2511:ℝ)*(169/200:ℝ)^11*kernel d.gLow d.gHigh:=by
  have E:=actual_mid_compare d hd
  have N:=mid_low_nonneg d
  have H:d.gHigh≤(500/31:ℝ)*kernel d.gLow d.gHigh:=by linarith [high_refined d hd]
  calc
    _≤(16/81:ℝ)*d.gMid:=by unfold midKernel;linarith
    _≤(16/81:ℝ)*((169/200:ℝ)^11*d.gHigh):=mul_le_mul_of_nonneg_left E (by norm_num)
    _≤(16/81:ℝ)*(169/200:ℝ)^11*((500/31:ℝ)*kernel d.gLow d.gHigh):=by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by ring

theorem actual_gap_sum {ι:Type*}(d:ι→GapDatum)(c:ℝ)
    (left:HasSum (fun i=>weight (d i).toDatum*midKernel (d i)) (S1 c))
    (right:HasSum (fun i=>weight (d i).toDatum*kernel (d i).gLow (d i).gHigh) (S2 c))
    (gap:∀i,weight (d i).toDatum=0 ∨ 7≤(d i).dim):
    S1 c≤(8000/2511:ℝ)*(169/200:ℝ)^11*S2 c:=by
  have Q(i:ι):weight (d i).toDatum*midKernel (d i)≤
      ((8000/2511:ℝ)*(169/200:ℝ)^11)*(weight (d i).toDatum*kernel (d i).gLow (d i).gHigh):=by
    rcases gap i with H|H
    · simp [H]
    · have E:=mul_le_mul_of_nonneg_left (gap_compare (d i) H) (weight_nonneg (d i).toDatum)
      convert E using 1 <;>ring
  have R:=right.mul_left ((8000/2511:ℝ)*(169/200:ℝ)^11)
  rw [←left.tsum_eq,←R.tsum_eq]
  exact left.summable.tsum_le_tsum Q R.summable

/-- A physical nonzero long OPE coefficient below dimension 7
is forced at c=2 under the actual BRR interacting crossing
input. All couplings, no finite spectral cutoff. -/
theorem SU3_long_gap {ι:Type*}(d:ι→GapDatum)
    (left:HasSum (fun i=>weight (d i).toDatum*midKernel (d i)) (S1 2))
    (right:HasSum (fun i=>weight (d i).toDatum*kernel (d i).gLow (d i).gHigh) (S2 2)):
    ∃i,0<weight (d i).toDatum ∧ (d i).dim<7:=by
  by_contra! H
  have G(i:ι):weight (d i).toDatum=0 ∨ 7≤(d i).dim:=by
    by_cases W:weight (d i).toDatum=0
    · exact Or.inl W
    · exact Or.inr (H i (lt_of_le_of_ne (weight_nonneg _) (Ne.symm W)))
  have E:=actual_gap_sum d 2 left right G
  have Q:=mul_le_mul_of_nonneg_left (SU3_source2.2.le)
    (show (0:ℝ)≤(8000/2511)*(169/200)^11 by positivity)
  norm_num at Q
  linarith [E,Q,SU3_source1.1]

#print axioms actual_gap_sum
#print axioms SU3_long_gap
end AdS5CFT4.SUSY.PositiveCrossing
