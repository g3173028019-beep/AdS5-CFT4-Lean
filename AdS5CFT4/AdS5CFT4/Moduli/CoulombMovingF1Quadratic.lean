import AdS5CFT4.Moduli.CoulombMovingF1Geometry
/-! Genuine quadratic worldsheet jet for a parallel displacement of
the stretched transverse string. The unit transverse arc-length
coordinate is unwarped radial distance, not tortoise distance. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingF1
open Real Set Filter
open scoped Topology

def fluctLag(T H v q ε:ℝ)(u:D3Transverse):ℝ:=
  -T*dynamicSpeed H (ε*v) (ε*q) u

def jetCoeff (H v q:ℝ):ℝ:=q^2/H-v^2

theorem actual_fluct_speed {H:ℝ}(Hp:0<H)(v q ε:ℝ)(u:D3Transverse)(un:‖u‖=1):
    dynamicSpeed H (ε*v) (ε*q) u=sqrt (1+ε^2*jetCoeff H v q):=by
  rw [dynamicSpeed,actual_determinant Hp,un]
  congr 1
  unfold jetCoeff
  ring

theorem fluct_ratio {H ε:ℝ}(Hp:0<H)(en:ε≠0)(v q T:ℝ)(u:D3Transverse)(un:‖u‖=1)
    (reg:0≤1+ε^2*jetCoeff H v q):
    (fluctLag T H v q ε u+T)/ε^2=
      -T*jetCoeff H v q/(sqrt (1+ε^2*jetCoeff H v q)+1):=by
  rw [fluctLag,actual_fluct_speed Hp v q ε u un]
  have P:0<sqrt (1+ε^2*jetCoeff H v q)+1:=by positivity
  have L:(1-sqrt (1+ε^2*jetCoeff H v q))*(sqrt (1+ε^2*jetCoeff H v q)+1)=
      -(ε^2*jetCoeff H v q):=by nlinarith [sq_sqrt reg]
  apply (div_eq_div_iff (pow_ne_zero 2 en) P.ne').mpr
  linear_combination T*L

theorem actual_quadratic_limit {H:ℝ}(Hp:0<H)(T v q:ℝ)(u:D3Transverse)(un:‖u‖=1):
    Tendsto (fun ε=>(fluctLag T H v q ε u+T)/ε^2) (𝓝[≠]0)
      (𝓝 (T/2*(v^2-q^2/H))):=by
  have Reg:∀ᶠ ε:ℝ in 𝓝 0,0≤1+ε^2*jetCoeff H v q:=by
    have K:Continuous (fun ε:ℝ=>1+ε^2*jetCoeff H v q):=by fun_prop
    have P:0<(fun ε:ℝ=>1+ε^2*jetCoeff H v q) 0:=by simp
    exact (K.continuousAt.eventually (Ioi_mem_nhds P)).mono fun ε he=>he.le
  have Q:ContinuousAt (fun ε:ℝ=> -T*jetCoeff H v q/(sqrt (1+ε^2*jetCoeff H v q)+1)) 0:=by
    have K:Continuous (fun ε:ℝ=>sqrt (1+ε^2*jetCoeff H v q)+1):=by fun_prop
    have J:ContinuousAt (fun _:ℝ=> -T*jetCoeff H v q) 0:=continuousAt_const
    exact J.div K.continuousAt (show sqrt (1+0^2*jetCoeff H v q)+1≠0 by positivity)
  have E:(fun ε:ℝ=> -T*jetCoeff H v q/(sqrt (1+ε^2*jetCoeff H v q)+1)) 0=T/2*(v^2-q^2/H):=by
    norm_num [jetCoeff];ring
  have H0: Tendsto (fun ε:ℝ=> -T*jetCoeff H v q/(sqrt (1+ε^2*jetCoeff H v q)+1))
      (𝓝[≠]0) (𝓝 (T/2*(v^2-q^2/H))):=by
    rw [←E]
    exact Q.tendsto.mono_left nhdsWithin_le_nhds
  apply H0.congr'
  filter_upwards [Reg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε h en
  exact (fluct_ratio Hp en v q T u un h).symm

#print axioms actual_fluct_speed
#print axioms actual_quadratic_limit
end AdS5CFT4.Moduli.MovingF1
