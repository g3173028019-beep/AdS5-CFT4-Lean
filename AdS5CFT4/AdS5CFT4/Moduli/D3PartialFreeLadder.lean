import AdS5CFT4.Moduli.D3OutgoingReference
import AdS5CFT4.Moduli.D3PartialWeighted

/-! An exact differential ladder for the weighted free exterior waves.
Only the previously measured free s-wave Laplace/Gamma reference is
needed. Each raise follows from the genuine radial ODE, preserving the
absolute large-x plane-wave normalization and determining the singular
small-x coefficient; no fresh assumed Hankel constant at each ℓ. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Filter Set
open scoped Topology

def basePair:FreePair 0 where
  g:=Jost.freeG
  v:=Jost.freeV
  d:=fun _ h=>Jost.waveJet h
  dd:=fun _ h=>by simpa using Jost.waveCurv h


def freeTower(ℓ:ℕ):FreePair ℓ:=ladder basePair ℓ
def datum(ℓ:ℕ):ℂ:=ladderDatum Jost.freeDatum ℓ

theorem datum_norm_all(ℓ:ℕ):
    ‖datum ℓ‖^2=(2:ℝ)^(2*ℓ+3)*((ℓ+1).factorial:ℝ)^2/Real.pi:=by
  rw [datum,ladderDatum_norm,Jost.datum_norm,pow_add]
  norm_num
  <;>ring

theorem datum_ne(ℓ:ℕ):datum ℓ≠0:=by
  intro z
  have L:=datum_norm_all ℓ
  rw [z,norm_zero,zero_pow (by decide:2≠0)] at L
  exact (ne_of_gt (by positivity:(0:ℝ)<(2:ℝ)^(2*ℓ+3)*((ℓ+1).factorial:ℝ)^2/Real.pi)) L.symm

private theorem real_zero_cast:
    Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>]0) (𝓝 0):=by
  have L:Tendsto (fun x:ℝ=>x) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp L

/-- The previously measured half-power integral is bounded at x→0.
Recover only this short slope lemma from the same exact Jost integral;
the free angular plane-projection or full-warp closure is not imported. -/
private theorem base_edge_slope:Tendsto (fun x:ℝ=>(x:ℂ)*Jost.freeV x) (𝓝[>]0) (𝓝 0):=by
  have sm:Tendsto (fun x:ℝ=>x) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have half:Tendsto (fun x:ℝ=>(x:ℂ)*Jost.phase x*Jost.J (1/2) x) (𝓝[>]0) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have m:=sm.mul (((sm.const_mul 2).const_add 1).mul_const Jost.b0|>.add_const Jost.b1)
    simp only [mul_zero,zero_add,zero_mul] at m
    apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ m
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x ht
    have hp:0<x:=ht
    have o:‖Jost.phase x‖=1:=by simp [Jost.phase,Complex.norm_exp]
    simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp,o,mul_one]
    exact mul_le_mul_of_nonneg_left (Jost.half_bound hp) hp.le
  have r:=(real_zero_cast.mul Jost.free_origin).const_mul I
  have other:=(half.const_mul 3).div_const (Jost.Z:ℂ)
  have both:=r.add other
  simp only [zero_mul,mul_zero,zero_div,add_zero] at both
  apply both.congr
  intro x
  simp [Jost.freeG,Jost.freeV,Jost.Jp]
  ring

theorem freeTower_origin(ℓ:ℕ):
    Tendsto (freeTower ℓ).g (𝓝[>]0) (𝓝 (datum ℓ)) ∧
      Tendsto (fun x:ℝ=>(x:ℂ)*(freeTower ℓ).v x) (𝓝[>]0) (𝓝 0):=
  ladder_origin basePair Jost.freeDatum ℓ Jost.free_origin base_edge_slope

def outScale(ℓ:ℕ)(x:ℝ):ℂ:=ladderScale (fun x=>Jost.phase x*((x^Jost.p:ℝ):ℂ)) ℓ x

theorem freeTower_outgoing(ℓ:ℕ):
    Tendsto (fun x:ℝ=>(freeTower ℓ).g x/outScale ℓ x) atTop (𝓝 1) ∧
      Tendsto (fun x:ℝ=>(freeTower ℓ).v x/outScale ℓ x) atTop (𝓝 I):=
  ladder_outgoing basePair (fun x=>Jost.phase x*((x^Jost.p:ℝ):ℂ)) ℓ
    (fun x xp=>mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (Real.rpow_pos_of_pos xp Jost.p).ne'))
    Jost.outgoing_amplitude Jost.outgoing_slope

/-- Outgoing normalization refers to the actual physical φ and φ′,
whose large-radius decay is x⁻⁵ᐟ² for every angular degree. -/
def physScale(x:ℝ):ℂ:=Jost.phase x*((x^Jost.p:ℝ):ℂ)/(x:ℂ)^4

theorem outScale_physical (ℓ:ℕ){x:ℝ}(xp:0<x):
    outScale ℓ x=physScale x*xPower ℓ x:=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  unfold outScale ladderScale physScale xPower
  rw [pow_add]
  field_simp [nx]
  <;>ring

theorem physical_free_normalized(ℓ:ℕ):
    Tendsto (fun x:ℝ=>fromG ℓ x ((freeTower ℓ).g x)/physScale x) atTop (𝓝 1) ∧
      Tendsto (fun x:ℝ=>fromSlope ℓ x ((freeTower ℓ).g x) ((freeTower ℓ).v x)/physScale x)
        atTop (𝓝 I):=by
  obtain ⟨g,v⟩:=freeTower_outgoing ℓ
  have sm:Tendsto (fun x:ℝ=>(x:ℂ)⁻¹) atTop (𝓝 0):=by
    have L:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp L
  constructor
  · apply g.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    rw [outScale_physical ℓ xp,fromG,div_div, mul_comm (physScale x)]
  · have L:=v.sub ((sm.const_mul (exponent ℓ)).mul g)
    simp only [mul_zero,zero_mul,sub_zero] at L
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    rw [fromSlope,outScale_physical ℓ xp]
    simp [div_eq_mul_inv,mul_inv_rev]
    ring

theorem normalized_partial_probability (ℓ:ℕ){f fp:ℝ→ℂ}
    (g:Tendsto (fun a:ℝ=>(a:ℂ)^(ℓ+4)*f a) (𝓝[>]0) (𝓝 (datum ℓ)))
    (s:Tendsto (fun a:ℝ=>((ℓ:ℂ)+4)*((a:ℂ)^(ℓ+4)*f a)+(a:ℂ)^(ℓ+5)*fp a) (𝓝[>]0) (𝓝 0)):
    Tendsto (fun a:ℝ=>absorption a (f a) (fp a)/a^(4*ℓ+8)) (𝓝[>]0)
      (𝓝 (Real.pi^2/((2:ℝ)^(4*ℓ+6)*((ℓ:ℝ)+2)^2*((ℓ+1).factorial:ℝ)^4))):=by
  have L:=partial_probability_limit ℓ (datum_ne ℓ) g s
  rw [show ‖datum ℓ‖^4=(‖datum ℓ‖^2)^2 by ring,datum_norm_all ℓ] at L
  convert L using 2
  rw [show 4*ℓ+6=(2*ℓ+3)*2 by omega,pow_mul]
  field_simp [Real.pi_ne_zero] <;>ring

#print axioms datum_norm_all
#print axioms freeTower_origin
#print axioms freeTower_outgoing
#print axioms physical_free_normalized
#print axioms normalized_partial_probability
end AdS5CFT4.Moduli.Absorb.Partial
