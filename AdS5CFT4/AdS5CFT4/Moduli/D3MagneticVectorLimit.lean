import AdS5CFT4.Moduli.D3MagneticVectorExchange
/-! The true small-field limit for two arbitrary magnetic vectors,
including the term proportional to their relative-angle cross
product before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair.Vector
open Real Filter Set
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross D scale)
open scoped Topology

def regularDen(b c:Vec):ℝ:=vNorm b*vNorm c+1+dot b c

theorem regularDen_pos(b c:Vec):0<regularDen b c:=by
  have H:=vector_angle_identity b c
  have hp:0<vNorm b*vNorm c:=mul_pos (vNorm_pos b) (vNorm_pos c)
  by_contra! hn
  unfold regularDen at hn
  have A:vNorm b*vNorm c≤ -(1+dot b c):=by linarith
  have B:0≤ -(1+dot b c):=hp.le.trans A
  have C:=mul_le_mul A A hp.le B
  have e:D3BornInfeld.sq (b-c)=0:=by
    nlinarith [H,C,D3BornInfeld.sq_nonnegative (b-c),D3BornInfeld.sq_nonnegative (cross b c)]
  have eq:b=c:=by
    by_contra h
    exact (D3BornInfeld.sq_positive (sub_ne_zero.mpr h)).ne' e
  subst c
  rw [←pow_two,vNorm_sq] at hn
  unfold D at hn
  change 1+D3BornInfeld.sq b+1+D3BornInfeld.sq b≤0 at hn
  linarith [D3BornInfeld.sq_nonnegative b]

theorem rationalized_difference(b c:Vec):
    vNorm b*vNorm c-(1+dot b c)=(D3BornInfeld.sq (b-c)+D3BornInfeld.sq (cross b c))/regularDen b c:=by
  apply (eq_div_iff (regularDen_pos b c).ne').mpr
  unfold regularDen
  calc
    _=(vNorm b*vNorm c)^2-(1+dot b c)^2:=by ring
    _=_:=vector_angle_identity b c

theorem cross_scale_pair(t:ℝ)(b c:Vec):
    cross (scale t b) (scale t c)=scale (t^2) (cross b c):=by
  funext i;fin_cases i <;>simp [cross,scale] <;>ring

theorem scale_sub_pair(t:ℝ)(b c:Vec):scale t b-scale t c=scale t (b-c):=by
  funext i;simp [scale];ring

theorem true_scaled_vector_exchange(b c:Vec)(t:ℝ)(tn:t≠0):
    exchangeCoeff (scale t b) (scale t c)/t^4=
      (D3BornInfeld.sq (b-c)+t^2*D3BornInfeld.sq (cross b c))^2/
      (vNorm (scale t b)*vNorm (scale t c)*(regularDen (scale t b) (scale t c))^2):=by
  rw [actual_vector_exchange_square,rationalized_difference,scale_sub_pair,cross_scale_pair,sq_scale,sq_scale]
  field_simp [tn,(vNorm_pos (scale t b)).ne',(vNorm_pos (scale t c)).ne',
    (regularDen_pos (scale t b) (scale t c)).ne']
  <;>ring

theorem actual_vector_quartic(b c:Vec):
    Tendsto (fun t=>exchangeCoeff (scale t b) (scale t c)/t^4) (𝓝[≠] (0:ℝ))
      (𝓝 ((D3BornInfeld.sq (b-c))^2/4)):=by
  let G:=fun t:ℝ=>(D3BornInfeld.sq (b-c)+t^2*D3BornInfeld.sq (cross b c))^2/
      (vNorm (scale t b)*vNorm (scale t c)*(regularDen (scale t b) (scale t c))^2)
  have H:Continuous (fun t:ℝ=>vNorm (scale t b)*vNorm (scale t c)*(regularDen (scale t b) (scale t c))^2):=by
    unfold regularDen vNorm D D3BornInfeld.sq dot scale
    fun_prop
  have N:Continuous (fun t:ℝ=>(D3BornInfeld.sq (b-c)+t^2*D3BornInfeld.sq (cross b c))^2):=by
    fun_prop
  have C:ContinuousAt G 0:=N.continuousAt.div H.continuousAt
    (mul_pos (mul_pos (vNorm_pos _) (vNorm_pos _)) (sq_pos_of_pos (regularDen_pos _ _))).ne'
  have E:G 0=(D3BornInfeld.sq (b-c))^2/4:=by
    have S:∀v:Vec,vNorm (scale 0 v)=1:=by intro v;unfold vNorm D;rw [sq_scale];norm_num
    have dd:dot (scale 0 b) (scale 0 c)=0:=by simp [dot,scale]
    unfold G regularDen
    rw [S,S,dd]
    ring
  rw [←E]
  apply C.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
  exact (true_scaled_vector_exchange b c t ht).symm

#print axioms regularDen_pos
#print axioms true_scaled_vector_exchange
#print axioms actual_vector_quartic
end AdS5CFT4.Moduli.MagneticPair.Vector
