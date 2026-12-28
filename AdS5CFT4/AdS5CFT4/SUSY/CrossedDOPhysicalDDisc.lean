import AdS5CFT4.SUSY.CrossedDOMonodromyPhase
/-! Actual physical crossed ordinary long-block dDisc positivity. The
literal initial wave is the positive real DO determinant times the
two external crossed factors. Its dDisc vanishes precisely when the
physical twist/2 differs from the external dimension by an integer,
on this separated interior sheet. No endpoint distribution is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter MarginalSpin PositiveLightcone Blocks
open scoped Topology

lemma actual_real_wave_positive(h:ℝ)(l:ℕ)(r a:ℝ)(H:0<h)(P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    0<lcRealWave h (h+(l+1:ℕ)) r a:=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  have U:=actual_lc_seed_pos h r H P
  have V:=actual_lc_seed_pos g a G A
  have C:0<r/a:=div_pos P.1 A.1
  have D:r/a<1:=(div_lt_one A.1).mpr RA
  have K:(r/a)^(l+1)<1:=pow_lt_one₀ C.le D (Nat.succ_ne_zero l)
  have E:=actual_seed_spin_ratio h r a l H P A RA.le
  have F:=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right K U) V
  have J:lcRealSeed g r*lcRealSeed h a<lcRealSeed h r*lcRealSeed g a:=by
    linarith only [E.trans_lt F]
  unfold lcRealWave
  exact mul_pos (div_pos (mul_pos P.1 A.1) (sub_pos.mpr RA)) (sub_pos.mpr J)

def crossedReal(δ h:ℝ)(l:ℕ)(a r:ℝ):ℝ:=
  ((1-a)/a)^δ*((1-r)/r)^δ*lcRealWave h (h+(l+1:ℕ)) r a

lemma actual_crossed_real_pos(δ h:ℝ)(l:ℕ)(a r:ℝ)(H:0<h)(P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    0<crossedReal δ h l a r:=by
  unfold crossedReal
  exact mul_pos (mul_pos (rpow_pos_of_pos (div_pos (sub_pos.mpr A.2) A.1) _)
    (rpow_pos_of_pos (div_pos (sub_pos.mpr P.2) P.1) _)) (actual_real_wave_positive h l r a H P A RA)

theorem actual_crossed_initial_real(δ h:ℝ)(l:ℕ)(a r:ℝ)(H:0<h)(P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    crossedWave δ (h+(l+1:ℕ)) h a r 0=(crossedReal δ h l a r:ℂ):=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  unfold crossedWave
  rw [LorentzInversion.wound_zero,(LocalCircleLog.turns r).1,show 1-(1-(r:ℂ))=(r:ℂ) by ring,
    actual_seed_path_zero h r P.1,actual_seed_path_zero g r P.1,
    LorentzInversion.base_real A.1 A.2,LorentzInversion.base_real P.1 P.2]
  calc
    _=((((1-a)/a)^δ:ℝ):ℂ)*((((1-r)/r)^δ:ℝ):ℂ)*
      block (seed 0 0 (g:ℂ)) (seed 0 0 (h:ℂ)) (a:ℂ) (r:ℂ):=by
      unfold block alternating
      dsimp [g]
      ring
    _=_:=by
      rw [symmetric_block,←actual_lc_wave h g r a H G P A RA.ne]
      unfold crossedReal
      simp only [Complex.ofReal_mul,g]

def physLow(Δ:ℝ)(l:ℕ):ℝ:=(Δ-(l:ℝ)-2)/2
def physicalDDisc(δ Δ:ℝ)(l:ℕ)(a r:ℝ):ℂ:=
  crossedDDisc δ (physLow Δ l+(l+1:ℕ)) (physLow Δ l) a r
def twistPhaseWeight(δ Δ:ℝ)(l:ℕ):ℝ:=2*(Real.sin (π*((Δ-(l:ℝ))/2-δ)))^2

theorem actual_phys_dDisc_real(δ Δ:ℝ)(l:ℕ)(a r:ℝ)(H:(l:ℝ)+2<Δ)
    (P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    physicalDDisc δ Δ l a r=(twistPhaseWeight δ Δ l*crossedReal δ (physLow Δ l) l a r:ℝ):=by
  have h:0<physLow Δ l:=by unfold physLow;linarith
  unfold physicalDDisc
  rw [actual_crossed_DO_dDisc,actual_crossed_initial_real _ _ _ _ _ h P A RA]
  push_cast
  unfold twistPhaseWeight
  have E:π*((Δ-(l:ℝ))/2-δ)=π*(physLow Δ l-δ)+π:=by unfold physLow;ring
  rw [E,Real.sin_add_pi,neg_sq]
  push_cast
  rfl

theorem actual_phys_dDisc_positive(δ Δ:ℝ)(l:ℕ)(a r:ℝ)(H:(l:ℝ)+2<Δ)
    (P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    0≤(physicalDDisc δ Δ l a r).re ∧ (physicalDDisc δ Δ l a r).im=0:=by
  have h:0<physLow Δ l:=by unfold physLow;linarith
  rw [actual_phys_dDisc_real δ Δ l a r H P A RA]
  constructor
  · change 0≤twistPhaseWeight δ Δ l*crossedReal δ (physLow Δ l) l a r
    exact mul_nonneg (by unfold twistPhaseWeight;positivity) (actual_crossed_real_pos δ _ _ a r h P A RA).le
  · exact Complex.ofReal_im _

theorem actual_phys_dDisc_zero_iff(δ Δ:ℝ)(l:ℕ)(a r:ℝ)(H:(l:ℝ)+2<Δ)
    (P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    physicalDDisc δ Δ l a r=0↔∃m:ℤ,((Δ-(l:ℝ))/2-δ)=(m:ℝ):=by
  have h:0<physLow Δ l:=by unfold physLow;linarith
  have B:0<crossedReal δ (physLow Δ l) l a r:=actual_crossed_real_pos δ _ _ a r h P A RA
  rw [actual_phys_dDisc_real δ Δ l a r H P A RA,Complex.ofReal_eq_zero,mul_eq_zero]
  simp only [B.ne',or_false,twistPhaseWeight,mul_eq_zero,OfNat.ofNat_ne_zero, false_or,pow_eq_zero_iff (by decide : 2≠0)]
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m,E⟩
    refine ⟨m,?_⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith only [E])
  · rintro ⟨m,E⟩
    exact ⟨m,by rw [E,mul_comm]⟩

#print axioms actual_crossed_initial_real
#print axioms actual_phys_dDisc_real
#print axioms actual_phys_dDisc_positive
#print axioms actual_phys_dDisc_zero_iff
end AdS5CFT4.SUSY.CrossedDO
