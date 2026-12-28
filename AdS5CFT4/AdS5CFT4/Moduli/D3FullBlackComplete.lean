import AdS5CFT4.Moduli.D3FullBlackFluxClosure
import AdS5CFT4.Moduli.D3VolumeBlackOffdiag
/-! Full classical exterior metric/F5 equations of the selected
nonextremal asymptotically flat D3 family with constant τ,
zero G3 and the genuine round S5. The angular calculation
holds at a local graph origin about any sphere point (round
isometry), and no source interior or quantum statement is made.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real VolumeWarp VolumeWarp.BlackDiag Localized Ix
open AdS5CFT4.Moduli.IIB
theorem rrIndex_injective:Function.Injective rrFrameIndex:=by
  intro i j h
  cases i <;> cases j
  · rfl
  · rename_i j;fin_cases j <;> norm_num [rrFrameIndex] at h
  · rename_i j;fin_cases j <;> norm_num [rrFrameIndex] at h
  · rename_i i;fin_cases i <;> norm_num [rrFrameIndex] at h
  · rename_i i j;fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [rrFrameIndex] at h)
  · rename_i i j;fin_cases i <;> fin_cases j <;> norm_num [rrFrameIndex] at h
  · rename_i i;fin_cases i <;> norm_num [rrFrameIndex] at h
  · rename_i i j;fin_cases i <;> fin_cases j <;> norm_num [rrFrameIndex] at h
  · rename_i i j;fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [rrFrameIndex] at h)
def fullRRmixed (L U:ℝ)(i j:Ix):ℝ:=
  RR.RRstress (fluxAmplitude L U) (rrFrameIndex i) (rrFrameIndex j)/
    RR.frameMetric (rrFrameIndex i) (rrFrameIndex i)
theorem actual_full_RR(L U:ℝ)(i j:Ix):
    fullRRmixed L U i j=if i=j then frameSource L U i else 0:=by
  by_cases e:i=j
  · subst j;rw [if_pos rfl];rfl
  · unfold fullRRmixed
    rw [RR.ordered_contraction,if_neg (fun h=>e (rrIndex_injective h)),if_neg e,zero_div]
theorem original_all_IIB_Einstein {L C h z:ℝ}(lp:0<L)(Cp:0<C)(hp:0<h)(hz:h<z):
    (∀i j:Ix,actualMixedAll (directWarp L C (h^4)) (innerWarp L (U L C)) z i j=
      fullRRmixed L (U L C z) i j)↔L^8=C*(C+h^4):=by
  constructor
  · intro h
    apply (original_diagonal_IIB lp Cp hp hz).mp
    intro i
    have j:=h i i
    rw [actual_all_diag,actual_full_RR,if_pos rfl] at j
    exact j
  · intro E i j
    rw [actual_full_RR]
    by_cases d:i=j
    · subst j
      rw [actual_all_diag,if_pos rfl]
      exact (original_diagonal_IIB lp Cp hp hz).mpr E i
    · rw [if_neg d,actual_all_offdiag hz d
        (fun w hw k=>direct_warp_jet lp Cp (hp.trans hw) (exterior_power hp hw) k)
        (fun _=>rfl)]
theorem full_exterior_equations {L C h:ℝ}(lp:0<L)(Cp:0<C)(hp:0<h)(E:L^8=C*(C+h^4))
    {χ:RR.PChart}(hz:h<χ.1 4)(hy:ysq χ.2<1):
    (∀i j:Ix,actualMixedAll (directWarp L C (h^4)) (innerWarp L (U L C)) (χ.1 4) i j=
      fullRRmixed L (U L C (χ.1 4)) i j)∧
    extDeriv (fullF5 L C) χ=0∧
    RR.HodgePair (RR.F5 (fluxAmplitude L (U L C (χ.1 4)))) (RR.F5 (fluxAmplitude L (U L C (χ.1 4)))):=
    ⟨(original_all_IIB_Einstein lp Cp hp hz).mpr E,true_full_D3_Bianchi lp Cp (hp.trans hz) hy,
      amplitude_selfdual L _⟩
#print axioms original_all_IIB_Einstein
#print axioms full_exterior_equations
end AdS5CFT4.Moduli.FullBlackD3
