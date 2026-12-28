import AdS5CFT4.SUSY.CrossedDOPacketDDisc
import AdS5CFT4.SUSY.BRRLightconePrimaryCompare
import AdS5CFT4.SUSY.LightconePrimaryMasks
import AdS5CFT4.SUSY.BRRLightconeLongLimit
/-! Bind the normally convergent crossed packet to the actual N=4
interacting BRR ordinary shifted-long expansion A=u² G_long.
Its crossed A term has external (u/v)^4, not (u/v)^2. The normalized
real positive OPE weights are taken from the true DO read and original
radial cells, so normal convergence here does not need a separate
unverified bound on large-spin OPE coefficients. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter Blocks MarginalSpin PositiveLightcone PositiveCrossing
open scoped Topology Classical

def brRWeight{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(i:ι):ℝ:=
  Classical.choose (actual_primary_low_wave_read (d i) (W i) (R i))

lemma actual_brRWeight_spec{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(i:ι):
    0≤brRWeight d W R i ∧ ∀x∈UnitOpen,∀y∈UnitOpen,x≠y→
      primaryBlock (d i) x y=brRWeight d W R i*lcRealWave (lcLowHalf (d i))
        (lcLowHalf (d i)+((d i).spin+1:ℕ)) x y:=
  Classical.choose_spec (actual_primary_low_wave_read (d i) (W i) (R i))

def brRPacket{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i)):LongPacket ι:=
  ⟨fun i=>lcLowHalf (d i),fun i=>(d i).spin,brRWeight d W R,
    fun i=>by unfold lcLowHalf;linarith [W i],fun i=>(actual_brRWeight_spec d W R i).1⟩

lemma actual_brRPacket_base{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(N:b≠a)(i:ι):
    (brRPacket d W R).base a b i=primaryBlock (d i) b a:=
  ((actual_brRWeight_spec d W R i).2 b B a A N).symm

lemma actual_brRPacket_summable{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(N:b≠a):
    Summable ((brRPacket d W R).base a b):=by
  have E:=actual_primary_mask_sum d S (fun _=>True) b a B A
  have J:Summable (fun i=>primaryBlock (d i) b a):=by simpa using E.1
  exact J.congr fun i=>(actual_brRPacket_base d W R a b A B N i).symm

lemma actual_brR_all_primary_sum{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    lcSum (allModes d) x y=∑'i,primaryBlock (d i) x y:=by
  have E:=(actual_primary_mask_sum d S (fun _=>True) x y X Y).2
  simp only [if_true] at E
  have J:lcSum (primaryMask d (fun _=>True)) x y=lcSum (allModes d) x y:=by
    unfold lcSum
    apply tsum_congr
    intro p
    rw [primaryMask,masked_cell,if_pos trivial]
  rw [J] at E
  exact E

lemma actual_brR_all_symmetric{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (R:∀i,DOBlockRead (d i))(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(N:x≠y):
    lcSum (allModes d) x y=lcSum (allModes d) y x:=by
  rw [actual_brR_all_primary_sum d S x y X Y,actual_brR_all_primary_sum d S y x Y X]
  apply tsum_congr
  intro i
  obtain ⟨c,E⟩:=R i
  apply Complex.ofReal_injective
  rw [E x X y Y N,E y Y x X N.symm]
  unfold dolanOsborn
  rw [symmetric_block]

/-- The actual crossed long contribution of the Ward-shifted A=u²G_long
BRR equation. The exponent four is determined by the literal physical
crossing source, including the original reduced prefactors. -/
theorem actual_BRRCrossed_A_factor{ι:Type*}(d:ι→PrimaryDatum)(q:ℝ)(C:BRRLongCrossing d q)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(N:x≠y):
    lcSum (allModes d) x y=
      (x*y/((1-x)*(1-y)))^4*lcSum (allModes d) (1-x) (1-y)+
      (x*y/((1-x)*(1-y)))^2*((x*y)^2*shortOff q (1-x) (1-y)-((1-x)*(1-y))^2*shortOff q x y-
      ((x*y)^2-((1-x)*(1-y))^2)-q*(x*y-(1-x)*(1-y))):=by
  have E:=C x X y Y N
  dsimp only at E
  field_simp [X.1.ne',Y.1.ne',show 1-x≠0 by linarith [X.2],show 1-y≠0 by linarith [Y.2]] at E ⊢
  linear_combination E

theorem actual_brRPacket_initial_crossed{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    (brRPacket d W R).wave 4 a r 0=
      ((((1-a)/a)^4*((1-r)/r)^4*lcSum (allModes d) a r:ℝ):ℂ):=by
  rw [actual_brR_all_symmetric d S R a r A P RA.ne',actual_brR_all_primary_sum d S r a P A]
  unfold LongPacket.wave
  simp only [Complex.ofReal_mul]
  rw [Complex.ofReal_tsum,←tsum_mul_left]
  apply tsum_congr
  intro i
  unfold LongPacket.cellWave LongPacket.g
  rw [actual_crossed_initial_real _ _ _ _ _ ((brRPacket d W R).h_pos i) P A RA]
  unfold crossedReal
  have E:=actual_brRPacket_base d W R a r A P RA.ne i
  unfold LongPacket.base at E
  rw [←E]
  simp only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,Complex.ofReal_mul,LongPacket.g]
  ring

theorem actual_brRPacket_holomorphic{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a r t:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    AnalyticAt ℂ ((brRPacket d W R).chart 4 a r t) (LocalCircleLog.path r t):=by
  let b:ℝ:=(r+a)/2
  have B:b∈UnitOpen:=⟨by dsimp [b];linarith [P.1,A.1],by dsimp [b];linarith [P.2,A.2]⟩
  have BA:b<a:=by dsimp [b];linarith
  have RB:r<b:=by dsimp [b];linarith
  exact actual_LongPacket_chart_analytic _ 4 a r t (r/2) b (actual_brRPacket_summable d W R S a b A B BA.ne)
    (by norm_num) P.1 (by positivity [P.1]) B A BA (by linarith [P.1]) RB

#print axioms actual_brRPacket_summable
#print axioms actual_BRRCrossed_A_factor
#print axioms actual_brRPacket_initial_crossed
#print axioms actual_brRPacket_holomorphic
end AdS5CFT4.SUSY.CrossedDO
