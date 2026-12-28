import AdS5CFT4.SUSY.BRRCrossedLongPacket
/-! Actual finite-coupling BRR crossed long-only Lorentzian dDisc:
positive, normally convergent interior sum, with the physical long
primary twist restored from the shifted ordinary dimension. This is
the crossed A contribution, not an assertion about separately
subtracted protected pieces or endpoints of the full inversion contour. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter Blocks MarginalSpin PositiveLightcone
open scoped Topology Classical

def brRPhase(d:PrimaryDatum):ℝ:=2*(Real.sin (π*((d.dim-4-(d.spin:ℝ))/2-2)))^2
def brRFactor(a r:ℝ):ℝ:=((1-a)/a)^4*((1-r)/r)^4

lemma actual_brRPhase_read(d:PrimaryDatum):
    2*(Real.sin (π*(lcLowHalf d-4)))^2=brRPhase d:=by
  unfold brRPhase
  have E:π*((d.dim-4-(d.spin:ℝ))/2-2)=π*(lcLowHalf d-4)+π:=by unfold lcLowHalf;ring
  rw [E,Real.sin_add_pi,neg_sq]

lemma actual_brRPhase_nonneg(d:PrimaryDatum):0≤brRPhase d:=by unfold brRPhase;positivity
lemma actual_brRPhase_le_two(d:PrimaryDatum):brRPhase d≤2:=by
  unfold brRPhase
  nlinarith [Real.cos_sq_add_sin_sq (π*((d.dim-4-(d.spin:ℝ))/2-2)),sq_nonneg (Real.cos (π*((d.dim-4-(d.spin:ℝ))/2-2)))]

lemma actual_brRPacket_phaseRead{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a)(i:ι):
    (brRPacket d W R).phaseRead 4 a r i=brRFactor a r*(brRPhase (d i)*primaryBlock (d i) r a):=by
  unfold LongPacket.phaseRead crossedReal brRFactor
  have E:=actual_brRPacket_base d W R a r A P RA.ne i
  unfold LongPacket.base at E
  rw [←E]
  have J:2*(Real.sin (π*((brRPacket d W R).h i-4)))^2=brRPhase (d i):=actual_brRPhase_read (d i)
  rw [J]
  simp only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,LongPacket.g]
  ring

theorem actual_brR_dDisc_spectral_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen):
    Summable (fun i=>brRPhase (d i)*primaryBlock (d i) r a):=by
  have E:=(actual_primary_mask_sum d S (fun _=>True) r a P A).1
  have H:Summable (fun i=>primaryBlock (d i) r a):=by simpa using E
  apply (H.mul_left 2).of_nonneg_of_le
  · intro i
    exact mul_nonneg (actual_brRPhase_nonneg _) (primaryBlock_nonneg _ r a P A)
  · intro i
    exact mul_le_mul_of_nonneg_right (actual_brRPhase_le_two _) (primaryBlock_nonneg _ r a P A)

theorem actual_BRRCrossed_long_dDisc{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    (brRPacket d W R).dDisc 4 a r=
      ((brRFactor a r*∑'i,brRPhase (d i)*primaryBlock (d i) r a:ℝ):ℂ):=by
  let b:ℝ:=(r+a)/2
  have B:b∈UnitOpen:=⟨by dsimp [b];linarith [P.1,A.1],by dsimp [b];linarith [P.2,A.2]⟩
  have BA:b<a:=by dsimp [b];linarith
  have RB:r<b:=by dsimp [b];linarith
  have E:=(actual_packet_dDisc_measured (brRPacket d W R) 4 a r (r/2) b
    (actual_brRPacket_summable d W R S a b A B BA.ne) (by norm_num) P (by positivity [P.1])
    B A BA (by linarith [P.1]) RB).2
  rw [E]
  simp_rw [actual_brRPacket_phaseRead d W R a r A P RA,tsum_mul_left]

theorem actual_BRRCrossed_long_dDisc_positive{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    0≤((brRPacket d W R).dDisc 4 a r).re ∧ ((brRPacket d W R).dDisc 4 a r).im=0:=by
  rw [actual_BRRCrossed_long_dDisc d W R S a r A P RA]
  constructor
  · rw [Complex.ofReal_re]
    apply mul_nonneg (by unfold brRFactor;positivity)
    exact tsum_nonneg fun i=>mul_nonneg (actual_brRPhase_nonneg _) (primaryBlock_nonneg _ r a P A)
  · exact Complex.ofReal_im _

#print axioms actual_brRPacket_phaseRead
#print axioms actual_BRRCrossed_long_dDisc
#print axioms actual_BRRCrossed_long_dDisc_positive
end AdS5CFT4.SUSY.CrossedDO
