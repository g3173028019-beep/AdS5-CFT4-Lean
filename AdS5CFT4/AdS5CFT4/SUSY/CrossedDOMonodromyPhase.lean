import AdS5CFT4.SUSY.CrossedDOMonodromyChart
/-! Exact clockwise/counterclockwise winding phases of the actual crossed
ordinary DO wave. High and low half-weight differ by spin+1, an integer,
so both antisymmetric seed products acquire the same net phase. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Filter Set Blocks LocalCircleLog
open scoped Topology

def phase(s:ℝ):ℂ:=Complex.exp (((2*π*s:ℝ):ℂ)*Complex.I)

lemma actual_phase_add(s t:ℝ):phase s*phase t=phase (s+t):=by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

lemma actual_phase_nat_shift(s:ℝ)(n:ℕ):phase (s+n)=phase s:=by
  rw [←actual_phase_add]
  have E:phase (n:ℝ)=1:=by
    unfold phase
    rw [show (((2*π*(n:ℝ):ℝ):ℂ)*Complex.I)=(n:ℂ)*(2*(π:ℂ)*Complex.I) by push_cast;ring,
      Complex.exp_nat_mul_two_pi_mul_I]
  rw [E,mul_one]

lemma actual_phase_neg_nat_shift(s:ℝ)(n:ℕ):phase (-(s+n))=phase (-s):=by
  unfold phase
  rw [show (((2*π*(-(s+n)):ℝ):ℂ)*Complex.I)= -(((2*π*(s+n):ℝ):ℂ)*Complex.I) by push_cast;ring,
    show (((2*π*(-s):ℝ):ℂ)*Complex.I)= -(((2*π*s:ℝ):ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_neg,Complex.exp_neg]
  exact congrArg Inv.inv (actual_phase_nat_shift s n)

lemma actual_seed_path_zero(h r:ℝ)(P:0<r):seedPath h r 0=seed 0 0 (h:ℂ) (r:ℂ):=by
  unfold seedPath seed
  rw [(turns r).1,(turns r).2.2.1,add_zero,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr P.ne'),
    ←Complex.ofReal_log P.le]
  rw [show 1-(1-(r:ℂ))=(r:ℂ) by ring]
  ring_nf

lemma actual_seed_path_plus(h r:ℝ):seedPath h r (2*π)=seedPath h r 0*phase h:=by
  unfold seedPath phase
  rw [(turns r).1,(turns r).2.1,(turns r).2.2.1,(turns r).2.2.2]
  rw [show (h:ℂ)*((Real.log r:ℂ)+2*(π:ℂ)*Complex.I)=(h:ℂ)*(Real.log r:ℂ)+
    (((2*π*h:ℝ):ℂ)*Complex.I) by push_cast;ring,Complex.exp_add]
  ring

lemma actual_seed_path_minus(h r:ℝ):seedPath h r (-2*π)=seedPath h r 0*phase (-h):=by
  unfold seedPath phase
  rw [(turns r).1,(LorentzInversion.turns_minus r).1,(turns r).2.2.1,(LorentzInversion.turns_minus r).2]
  rw [show (h:ℂ)*((Real.log r:ℂ)-2*(π:ℂ)*Complex.I)=(h:ℂ)*(Real.log r:ℂ)+
    (((2*π*(-h):ℝ):ℂ)*Complex.I) by push_cast;ring,Complex.exp_add]
  ring

theorem actual_crossed_wave_plus(δ h a r:ℝ)(l:ℕ):
    crossedWave δ (h+(l+1:ℕ)) h a r (2*π)=
      crossedWave δ (h+(l+1:ℕ)) h a r 0*phase (h-δ):=by
  unfold crossedWave
  rw [(turns r).2.1,(turns r).1,LorentzInversion.wound_plus,LorentzInversion.wound_zero δ r,
    actual_seed_path_plus,actual_seed_path_plus,actual_phase_nat_shift]
  have E:Complex.exp (-((2*π*δ:ℝ):ℂ)*Complex.I)*phase h=phase (h-δ):=by
    rw [show Complex.exp (-((2*π*δ:ℝ):ℂ)*Complex.I)=phase (-δ) by unfold phase;congr 1;push_cast;ring,
      actual_phase_add,show -δ+h=h-δ by ring]
  rw [←E]
  ring

theorem actual_crossed_wave_minus(δ h a r:ℝ)(l:ℕ):
    crossedWave δ (h+(l+1:ℕ)) h a r (-2*π)=
      crossedWave δ (h+(l+1:ℕ)) h a r 0*phase (-(h-δ)):=by
  unfold crossedWave
  rw [(LorentzInversion.turns_minus r).1,(turns r).1,LorentzInversion.wound_minus,LorentzInversion.wound_zero δ r,
    actual_seed_path_minus,actual_seed_path_minus,actual_phase_neg_nat_shift]
  rw [show Complex.exp (((2*π*δ:ℝ):ℂ)*Complex.I)=phase δ by rfl,
    show -(h-δ)=δ + -h by ring,←actual_phase_add]
  ring

def crossedDDisc(δ g h a r:ℝ):ℂ:=
  crossedWave δ g h a r 0-(crossedWave δ g h a r (2*π)+crossedWave δ g h a r (-2*π))/2

theorem actual_crossed_DO_dDisc(δ h a r:ℝ)(l:ℕ):
    crossedDDisc δ (h+(l+1:ℕ)) h a r=
      ((2*(Real.sin (π*(h-δ)))^2:ℝ):ℂ)*crossedWave δ (h+(l+1:ℕ)) h a r 0:=by
  unfold crossedDDisc
  rw [actual_crossed_wave_plus,actual_crossed_wave_minus,←mul_add,mul_div_assoc]
  have E:(phase (h-δ)+phase (-(h-δ)))/2=(Real.cos (2*π*(h-δ)):ℂ):=by
    unfold phase
    rw [show (((2*π*(-(h-δ)):ℝ):ℂ)*Complex.I)= -((2*π*(h-δ):ℝ):ℂ)*Complex.I by push_cast;ring,
      add_comm, LorentzInversion.phase_average]
  rw [E,show Real.cos (2*π*(h-δ))=1-2*(Real.sin (π*(h-δ)))^2 by rw [show 2*π*(h-δ)=2*(π*(h-δ)) by ring, Real.cos_two_mul'];nlinarith [Real.sin_sq_add_cos_sq (π*(h-δ))]]
  push_cast
  ring

#print axioms actual_crossed_wave_plus
#print axioms actual_crossed_wave_minus
#print axioms actual_crossed_DO_dDisc
end AdS5CFT4.SUSY.CrossedDO
