import AdS5CFT4.Moduli.D3MagneticPairExchange
/-! True small common magnetic-field limit of the normalized
massless interaction. Rationalization before taking t→0 avoids
a formal subtraction of two leading square roots. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair
open Real Filter Set
open scoped Topology

def pairMassFactor(f g:ℝ):ℝ:=massFactor f*massFactor g
def regularDen(f g:ℝ):ℝ:=pairMassFactor f g+1+f*g

theorem pairMassFactor_pos(f g:ℝ):0 < pairMassFactor f g:=mul_pos (factor_pos f) (factor_pos g)

theorem regularDen_pos(f g:ℝ):0 < regularDen f g:=by
  have H:=angle_square_identity f g
  have hp:0<pairMassFactor f g:=pairMassFactor_pos f g
  unfold pairMassFactor at hp
  by_contra! hn
  unfold regularDen pairMassFactor at hn
  have H1:0≤(f-g)^2:=sq_nonneg _
  have A:massFactor f*massFactor g≤ -(1+f*g):=by linarith
  have B:0≤ -(1+f*g):=hp.le.trans A
  have C:=mul_le_mul A A hp.le B
  have D:(f-g)^2=0:=by nlinarith [H,C,H1]
  have eq:f=g:=sub_eq_zero.mp (sq_eq_zero_iff.mp D)
  subst g
  rw [←pow_two,factor_sq] at hn
  nlinarith [sq_nonneg f]

theorem rationalized_exchange_diff(f g:ℝ):
    pairMassFactor f g-(1+f*g)=(f-g)^2/regularDen f g:=by
  apply (eq_div_iff (regularDen_pos f g).ne').mpr
  unfold regularDen pairMassFactor
  calc
    _=(massFactor f*massFactor g)^2-(1+f*g)^2:=by ring
    _=_:=angle_square_identity f g

theorem true_scaled_exchange(f g t:ℝ)(tn:t≠0):
    exchangeCoeff (t*f) (t*g)/t^4=(f-g)^4/
      (pairMassFactor (t*f) (t*g)*(regularDen (t*f) (t*g))^2):=by
  rw [actual_exchange_square]
  change (pairMassFactor (t*f) (t*g)-(1+(t*f)*(t*g)))^2/
    pairMassFactor (t*f) (t*g)/t^4=_
  rw [rationalized_exchange_diff]
  field_simp [tn,(regularDen_pos (t*f) (t*g)).ne',(pairMassFactor_pos (t*f) (t*g)).ne']
  <;>ring

theorem actual_exchange_quartic(f g:ℝ):
    Tendsto (fun t:ℝ=>exchangeCoeff (t*f) (t*g)/t^4) (𝓝[≠] (0:ℝ)) (𝓝 ((f-g)^4/4)):=by
  let G:=fun t:ℝ=>(f-g)^4/(pairMassFactor (t*f) (t*g)*(regularDen (t*f) (t*g))^2)
  have D:Continuous (fun t:ℝ=>pairMassFactor (t*f) (t*g)*(regularDen (t*f) (t*g))^2):=by
    unfold regularDen pairMassFactor massFactor
    fun_prop
  have C:ContinuousAt G 0:=by
    have h:0<pairMassFactor (0*f) (0*g)*(regularDen (0*f) (0*g))^2:=
      mul_pos (pairMassFactor_pos _ _) (sq_pos_of_pos (regularDen_pos _ _))
    exact (continuous_const.continuousAt (x:=0)).div (D.continuousAt) h.ne'
  have E:G 0=(f-g)^4/4:=by unfold G regularDen pairMassFactor massFactor;norm_num
  rw [←E]
  apply C.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
  exact (true_scaled_exchange f g t ht).symm

#print axioms regularDen_pos
#print axioms true_scaled_exchange
#print axioms actual_exchange_quartic
end AdS5CFT4.Moduli.MagneticPair
