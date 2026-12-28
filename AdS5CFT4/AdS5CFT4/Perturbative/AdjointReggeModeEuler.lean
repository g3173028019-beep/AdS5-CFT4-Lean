import AdS5CFT4.Perturbative.AdjointReggeModeMellin

/-! Compare the measured nonzero-harmonic spectrum against the
actual Euler partial-fraction form of the adjoint BFKL energy.
A telescoping absolutely summable harmonic difference cancels the
finite same-sign angular partition. No residue contour is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory Filter Finset
open scoped Topology

def shiftTerm(k m:ℕ):ℝ:=1/freq m-1/freq (m+k)
def stepTerm(k m:ℕ):ℝ:=1/freq (m+k)-1/freq (m+k+1)

theorem step_sum(k:ℕ):HasSum (stepTerm k) (1/freq k):=by
  have P(m:ℕ):0≤stepTerm k m:=by
    unfold stepTerm freq
    push_cast
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  apply (hasSum_iff_tendsto_nat_of_nonneg P (1/freq k)).mpr
  have T:Tendsto (fun N:ℕ=>freq (N+k)) atTop atTop:=by
    unfold freq
    push_cast
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have U:Tendsto (fun N:ℕ=>1/freq (N+k)) atTop (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp T
  have V:=tendsto_const_nhds (x:=1/freq k) |>.sub U
  rw [sub_zero] at V
  have Q(N:ℕ):(∑m∈range N,stepTerm k m)=1/freq k-1/freq (N+k):=by
    induction N with
    | zero=>simp
    | succ N ih=>
      rw [sum_range_succ,ih];unfold stepTerm
      rw [show N+1+k=N+k+1 by omega];ring
  apply V.congr'
  filter_upwards with N
  exact (Q N).symm

theorem shift_sum(k:ℕ):HasSum (shiftTerm k) (harmonicK k):=by
  induction k with
  | zero=>
    have E:shiftTerm 0=fun _=>0:=by funext m;simp [shiftTerm]
    rw [E,show harmonicK 0=0 by simp [harmonicK]]
    exact hasSum_zero
  | succ k ih=>
    have S:=ih.add (step_sum k)
    rw [show harmonicK (k+1)=harmonicK k+1/freq k by unfold harmonicK;rw [sum_range_succ]]
    apply S.congr_fun
    intro m
    unfold shiftTerm stepTerm
    rw [show m+(k+1)=m+k+1 by omega]
    ring

def eulerTerm(k m:ℕ)(w:ℝ):ℝ:=2/freq m-4*rate k m/(rate k m^2+w^2)
def eigenEuler(k:ℕ)(w:ℝ):ℝ:= -2*freq k/den k w+∑'m,eulerTerm k m w

theorem actual_euler_split(k m:ℕ)(w:ℝ):eulerTerm k m w=
    den k w*mixedPeriod k m w+shiftTerm (k+1) m:=by
  unfold eulerTerm den mixedPeriod shiftTerm rate freq
  push_cast
  have M:0<(m:ℝ)+1:=by positivity
  have K:0<(k:ℝ)+1:=by positivity
  have P:0<2*((m:ℝ)+1)+((k:ℝ)+1):=by positivity
  have N:0<(m:ℝ)+1+((k:ℝ)+1):=by positivity
  field_simp [M.ne',N.ne',show (m:ℝ)+(k:ℝ)+1+1≠0 by positivity,
    show (2*((m:ℝ)+1)+((k:ℝ)+1))^2+w^2≠0 by positivity]
  <;>ring

theorem actual_euler_sum(k:ℕ)(w:ℝ):
    Summable (fun m=>eulerTerm k m w) ∧
    eigenEuler k w= -2*freq k/den k w+den k w*(∑'m,mixedPeriod k m w)+harmonicK (k+1):=by
  have S:=hasSum_integral_of_summable_integral_norm (fun m=>(actual_mixed k m w).1) (actual_mixed_abs k w)
  have T:Summable (fun m=>mixedPeriod k m w):=by simpa only [(actual_mixed k _ w).2] using S.summable
  have V:=T.hasSum.mul_left (den k w) |>.add (shift_sum (k+1))
  simp_rw [←actual_euler_split] at V
  refine ⟨V.summable,?_⟩
  unfold eigenEuler;rw [V.tsum_eq];ring

theorem actual_eigen_readout(k:ℕ)(w:ℝ):
    radialSpectrum k w=signK k*4*eigenEuler k w/den k w:=by
  rw [(actual_euler_sum k w).2]
  have H:harmonicK (k+1)=harmonicK k+1/freq k:=by unfold harmonicK;rw [sum_range_succ]
  rw [H];unfold radialSpectrum den
  field_simp [(freq_pos k).ne',show freq k^2+w^2≠0 by positivity [freq_pos k]]
  <;>ring

theorem source_euler_term(k m:ℕ)(ν:ℝ):
    eulerTerm k m (2*ν)=2/freq m-2*(freq m+freq k/2)/((freq m+freq k/2)^2+ν^2):=by
  unfold eulerTerm rate
  have M:=freq_pos m
  have K:=freq_pos k
  field_simp [show (freq m+freq k/2)^2+ν^2≠0 by positivity,
    show (2*freq m+freq k)^2+(2*ν)^2≠0 by positivity,(freq_pos m).ne']
  <;>ring

theorem actual_source_nonzero(k:ℕ)(ν:ℝ):
    (∫x,originalMode k (2*ν) x)=
      signK k*eigenEuler k (2*ν)/(ν^2+freq k^2/4):=by
  rw [actual_nonzero_transform,actual_eigen_readout]
  unfold den
  field_simp [show ν^2+freq k^2/4≠0 by positivity [freq_pos k],
    show freq k^2+(2*ν)^2≠0 by positivity [freq_pos k]]
  <;>ring

#print axioms shift_sum
#print axioms actual_source_nonzero
end AdS5CFT4.Perturbative.AdjointRegge
