import AdS5CFT4.Perturbative.KonishiInclusiveJet
import AdS5CFT4.Perturbative.QSCHahnReadout

/-! Real inclusive UV readout, independently compared with the genuine
S=2 twist-two Baxter polynomial. The RG convention is
μ d/dμ K_R=−γ K_R, so μ d/dμ σ_R=−2γ σ_R with fixed conformal coupling.
The one-loop coefficient is read from the actual inclusive limit,
not imported as its presumed anomalous dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInclusive
open Real Filter Complex
open scoped Topology
open InclusiveBPS (punct id_lim virtNorm virt_timelike_lim)

def noFlavorExtra (L a : ℝ) := 12/a*(Real.exp (a*L)/(1+2*a))*
  (virtNorm a*Real.cos (Real.pi*a))

theorem flavor_shift (L : ℝ) :
    Tendsto (fun a=>bareExtra L a-noFlavorExtra L a) punct (𝓝 (-4)) := by
  have H:=timelike_gamma_first_jet.mul id_lim
  simp only [mul_zero] at H
  have G := H.add (tendsto_const_nhds (x:=1) (f:=punct))
  rw [zero_add] at G
  have T : Tendsto (fun a=>virtNorm a*Real.cos (Real.pi*a)) punct (𝓝 1) := by
    apply G.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h : a≠0 := ha
    field_simp [h] <;>ring
  have E : Tendsto (fun a:ℝ=>Real.exp (a*L)/(1+2*a)) punct (𝓝 1) := by
    have C : ContinuousAt (fun a:ℝ=>Real.exp (a*L)/(1+2*a)) 0 :=
      ((Real.continuous_exp.continuousAt.comp (continuous_id.mul continuous_const).continuousAt).div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt (by norm_num))
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have D : Tendsto (fun a:ℝ=>(-4)*(Real.exp (a*L)/(1+2*a))*(virtNorm a*Real.cos (Real.pi*a))) punct (𝓝 (-4)) := by
    have D0 := (E.mul T).const_mul (-4)
    simpa only [mul_one,mul_assoc] using D0
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : a≠0 := ha
  unfold bareExtra noFlavorExtra elementary
  rw [flavor_ratio]
  -- No division by 1+2a is required in this algebraic difference.
  rw [show (1-a/3)*Real.exp (a*L)/(1+2*a)=(1-a/3)*(Real.exp (a*L)/(1+2*a)) by ring]
  field_simp [h] <;>ring

/-- Deficient fixed-six-scalar scheme differs by +4 in its virtual finite part. -/
theorem fixed_six_wrong_constant {Q M : ℝ} (hQ : 0<Q) (hM : 0<M) :
    Tendsto (fun a=>InclusiveBPS.realRate a Q M+InclusiveBPS.virtualRate a Q M+
      noFlavorExtra (Real.log (Q/M)) a-12/a) (𝓝[>] (0:ℝ)) (𝓝 (12*Real.log (Q/M)-24)) := by
  have T:=(inclusive_NLO hQ hM).sub ((flavor_shift (Real.log (Q/M))).mono_left InclusiveBPS.right_sub_punct)
  rw [show 12*Real.log (Q/M)-28-(-4)=12*Real.log (Q/M)-24 by ring] at T
  apply T.congr'
  exact Eventually.of_forall (fun a=>by ring)

/-- Actual renormalized NLO coefficient, μ=exp(s), M=μ². -/
def spectralCoefficient (Q s : ℝ) :=
  12*Real.log (Q/Real.exp (2*s))-28

theorem actual_scale_slope {Q : ℝ} (hQ : 0<Q) (s : ℝ) :
    HasDerivAt (spectralCoefficient Q) (-24) s := by
  have E : spectralCoefficient Q = fun s=>12*(Real.log Q-2*s)-28 := by
    funext t
    unfold spectralCoefficient
    rw [Real.log_div hQ.ne' (Real.exp_pos _).ne',Real.log_exp]
  rw [E]
  have H := (((hasDerivAt_const s (Real.log Q)).sub ((hasDerivAt_id s).const_mul 2)).const_mul 12).sub_const 28
  convert H using 1
  · funext t
    rfl
  · norm_num

theorem gamma_matches_actual_Baxter (g : ℂ) :
    let u := Complex.I/2
    2*Complex.I*g^2*(QSC.Hahn.qPrime 2 u/QSC.Hahn.q 2 u-
      QSC.Hahn.qPrime 2 (-u)/QSC.Hahn.q 2 (-u))=12*g^2 := by
  dsimp only
  have H:=QSC.Hahn.exact_gamma 1 g
  norm_num [harmonic, Finset.sum_range_succ] at H
  convert H using 1 <;> ring

#print axioms flavor_shift
#print axioms fixed_six_wrong_constant
#print axioms actual_scale_slope
#print axioms gamma_matches_actual_Baxter
end AdS5CFT4.Perturbative.KonishiInclusive
