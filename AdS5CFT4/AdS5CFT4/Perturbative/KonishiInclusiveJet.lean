import AdS5CFT4.Perturbative.KonishiInclusiveBubble
import AdS5CFT4.Perturbative.InclusiveBPSKLN
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Konishi NLO form factor input (arXiv:1410.8485 §§4–5):
the excess virtual two-particle channel is −6 (Nφ/6) times
the bubble. The real channels reduce to the same normalized inclusive
BPS rate; that established KLN cancellation is reused. In DRED
Nφ=10−D=6+2ε. The timelike i0 continuation of the scalar bubble
has real part cΓ cos(πε)e^{−ε L}/[ε(1−2ε)]. We use a=−ε as in the
real-emission channel. The actual bubble integral is rigorously
evaluated on the opposite UV-convergent side; its Gamma expression
is continued as the specified DRED input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInclusive
open Real Filter
open scoped Topology
open InclusiveBPS (punct id_lim virtNorm virt_timelike_lim)

/-- 10d vector reduction retains this many scalar flavors in DRED. -/
def flavorCount (a : ℝ) := 10-(4+2*a)
def flavorRatio (a : ℝ) := flavorCount a/6

theorem flavor_ratio (a : ℝ) : flavorRatio a=1-a/3 := by
  unfold flavorRatio flavorCount
  ring

def elementary (L a : ℝ) := flavorRatio a*exp (a*L)/(1+2*a)
def bareExtra (L a : ℝ) := 12/a*elementary L a*(virtNorm a*cos (π*a))

theorem elementary_derivative (L : ℝ) :
    HasDerivAt (elementary L) (L-7/3) 0 := by
  have A : HasDerivAt (fun a:ℝ=>1-a/3) (-1/3) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).div_const 3) using 1 <;> try norm_num
    funext a
    simp only [Pi.sub_apply,Pi.add_apply,id_eq] <;> ring
  have B : HasDerivAt (fun a:ℝ=>exp (a*L)) L 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const L).exp using 1 <;> simp
  have C : HasDerivAt (fun a:ℝ=>1+2*a) 2 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul 2) using 1 <;> try norm_num
    funext a
    simp only [Pi.sub_apply,Pi.add_apply,id_eq] <;> ring
  have D := (A.mul B).div C (by norm_num)
  convert D using 1
  · ext a
    simp [elementary,flavor_ratio]
  · simp
    ring

theorem elementary_limit (L : ℝ) :
    Tendsto (elementary L) punct (𝓝 1) := by
  have H := (elementary_derivative L).continuousAt.tendsto
  simpa [elementary,flavor_ratio] using H.mono_left nhdsWithin_le_nhds

theorem elementary_jet (L : ℝ) :
    Tendsto (fun a=>(elementary L a-1)/a) punct (𝓝 (L-7/3)) := by
  have H := (elementary_derivative L).tendsto_slope
  apply H.congr'
  exact Eventually.of_forall (fun a=>by simp [slope,elementary,flavor_ratio,div_eq_mul_inv,mul_comm])

theorem timelike_gamma_first_jet :
    Tendsto (fun a=>(virtNorm a*cos (π*a)-1)/a) punct (𝓝 0) := by
  have H:=virt_timelike_lim.mul id_lim
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : a≠0 := ha
  field_simp [h]

theorem renormalized_excess (L : ℝ) :
    Tendsto (fun a=>bareExtra L a-12/a) punct (𝓝 (12*L-28)) := by
  have H:=((elementary_limit L).mul timelike_gamma_first_jet).add (elementary_jet L)
  simp only [mul_zero,zero_add] at H
  have T:=H.const_mul 12
  rw [show 12*(L-7/3)=12*L-28 by ring] at T
  apply T.congr'
  exact Eventually.of_forall (fun a=>by unfold bareExtra; dsimp; ring)

theorem inclusive_NLO {Q M : ℝ} (hQ : 0<Q) (hM : 0<M) :
    Tendsto (fun a=>InclusiveBPS.realRate a Q M+InclusiveBPS.virtualRate a Q M+
      bareExtra (log (Q/M)) a-12/a) (𝓝[>] (0:ℝ)) (𝓝 (12*log (Q/M)-28)) := by
  have T := (renormalized_excess (log (Q/M))).mono_left InclusiveBPS.right_sub_punct
  have H := (InclusiveBPS.actual_KLN hQ hM).add T
  simp only [zero_add] at H
  apply H.congr'
  exact Eventually.of_forall (fun a=>by ring)

#print axioms renormalized_excess
#print axioms inclusive_NLO
end AdS5CFT4.Perturbative.KonishiInclusive
