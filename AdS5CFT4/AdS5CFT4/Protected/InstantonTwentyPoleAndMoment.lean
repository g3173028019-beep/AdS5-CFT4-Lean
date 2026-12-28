import AdS5CFT4.Protected.InstantonTwentyMellinLog
import AdS5CFT4.Protected.InstantonTwentyUniformOPE
import AdS5CFT4.Protected.HiddenTen3333LocalLog
/-! At the actual first shifted Mellin pole s=-k, t=2+freq y
the crossed Gamma factors stay regular. The raw measured log
does not itself identify an SU4 irrep or one eigenstate: the
physical finite sum moment requires an explicit OPE matching
input and external source/fugacity normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open Real MeasureTheory Filter Set
open AdS5CFT4.SUSY.BetaContour
open AdS5CFT4.Protected.HiddenTen.ThreeRow (logCharacter actual_character)
open scoped Topology

lemma gamma_regular(y:ℝ)(m:ℕ): (2-freq y:ℂ)≠-(m:ℂ):=by
 intro H
 have E:=congrArg Complex.re H
 simp [freq] at E
 linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem true_local_pole(k:ℕ)(y:ℝ):
 Tendsto (fun w:ℂ=>w^2*analyticGamma k (-(k:ℂ)+w) (2+freq y)) (𝓝[≠] 0)
   (𝓝 (Complex.Gamma (2+freq y)^2*Complex.Gamma (2-freq y)^2)):=by
 have C:ContinuousAt (fun w:ℂ=>Complex.Gamma (2-freq y-w)) 0:=by
   have A:ContinuousAt (fun w:ℂ=>2-freq y-w) 0:=continuousAt_const.sub continuousAt_id
   have H:ContinuousAt Complex.Gamma ((fun w:ℂ=>2-freq y-w) 0):=by
     simpa using Complex.continuousAt_Gamma (2-freq y) (gamma_regular y)
   exact H.comp A
 have HC:Tendsto (fun w:ℂ=>Complex.Gamma (2-freq y-w)) (𝓝[≠] 0) (𝓝 (Complex.Gamma (2-freq y))):=by
   have H:=C.tendsto.mono_left (show 𝓝[≠] (0:ℂ)≤𝓝 (0:ℂ) from nhdsWithin_le_nhds)
   simpa using H
 have C0:Tendsto (fun _:ℂ=>Complex.Gamma (2+freq y)^2) (𝓝[≠] 0)
    (𝓝 (Complex.Gamma (2+freq y)^2)):=tendsto_const_nhds
 have H:= (outer_pole.mul C0).mul (HC.pow 2)
 rw [one_mul] at H
 refine H.congr' (Eventually.of_forall (fun w=>?_))
 simp only [analyticGamma]
 rw [show -(k:ℂ)+w+k=w by ring,
     show 4-(w+(2+freq y))=2-freq y-w by ring]
 ring

theorem true_local_log(k:ℕ)(y:ℝ)(L:ℂ):
 Tendsto (fun w:ℂ=>w^2*analyticGamma k (-(k:ℂ)+w) (2+freq y)*logCharacter L w) (𝓝[≠] 0)
  (𝓝 (-(Complex.Gamma (2+freq y)^2*Complex.Gamma (2-freq y)^2)*L)):=by
 convert (true_local_pole k y).mul (actual_character L) using 1 <;>ring

/-- Literal finite-state leading power derivative. An OPE
identification with the selected source is separate. -/
theorem primary_moment {ι:Type*}[Fintype ι](c γ:ι→ℝ)(p:ℝ){U:ℝ}(hU:0<U):
 HasDerivAt (fun ε:ℝ=>∑i:ι,c i*U^(p+ε*γ i/2))
   (U^p*log U*(∑i:ι,c i*γ i)/2) 0:=by
 classical
 have H(i:ι):HasDerivAt (fun ε:ℝ=>c i*U^(p+ε*γ i/2))
    (c i*U^p*log U*γ i/2) 0:=by
   have K:=(((((hasDerivAt_id (0:ℝ)).mul_const (γ i)).div_const 2).const_add p).const_mul (log U)).exp.const_mul (c i)
   convert K using 1
   · funext ε;rw [Real.rpow_def_of_pos hU];simp only [id_eq] <;>ring_nf
   · rw [Real.rpow_def_of_pos hU];simp;ring
 convert HasDerivAt.sum (u:=Finset.univ) (fun i _=>H i) using 1
 · funext ε;simp [Finset.sum_apply]
 · rw [Finset.mul_sum,Finset.sum_div]
   apply Finset.sum_congr rfl
   intro i _
   ring

theorem neutral_weighted_moment {ι:Type*}[Fintype ι](c γ:ι→ℝ)(M:ℝ)
 (physical_matching:Tendsto (fun U:ℝ=>M*(neutral U 1/(U^2*log U))) (𝓝[>] 0)
   (𝓝 ((∑i:ι,c i*γ i)/2))):
 (∑i:ι,c i*γ i)= -(M*π^2/42):=by
 have H:=neutral_log.const_mul M
 have E:=tendsto_nhds_unique physical_matching H
 linarith

#print axioms true_local_pole
#print axioms true_local_log
#print axioms primary_moment
#print axioms neutral_weighted_moment
end AdS5CFT4.Protected.InstantonTwentyOPE
