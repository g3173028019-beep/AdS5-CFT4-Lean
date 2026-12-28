import AdS5CFT4.Perturbative.BESBMNUniformChart

/-! Strong BMN spectral charges on *moving* actual state momenta.
The fixed-P limit alone cannot be substituted into a varying
Bethe root; the uniform sine-Lipschitz estimate supplies that step. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem moving_gsin{g P:ℕ→ℝ}{p:ℝ}(G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p)):
    Tendsto (fun L=>g L*sin (P L/g L)) atTop (𝓝 p):=by
  have A: Tendsto (fun L=>g L*sin (p/g L)) atTop (𝓝 p):=(gsin_bmn_limit p).comp G
  have T:Tendsto (fun L=>|P L-p|) atTop (𝓝 0):=by
    simpa only [sub_self,abs_zero] using (P0.sub_const p).abs
  have B:Tendsto (fun L=>g L*sin (P L/g L)-g L*sin (p/g L)) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ T
    filter_upwards [G (eventually_gt_atTop (0:ℝ))] with L J
    change 0<g L at J
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_pos J]
    calc
      _≤g L*|P L/g L-p/g L|:=mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) J.le
      _=_:=by rw [←sub_div,abs_div,abs_of_pos J];field_simp [J.ne']
  have C:=B.add A
  rw [zero_add] at C
  apply C.congr
  intro L
  ring

theorem moving_bmn_energy{g P:ℕ→ℝ}{p:ℝ}(G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p)):
    Tendsto (fun L=>energy (g L) (P L/g L)) atTop (𝓝 (bmnEnergy p)):=by
  have A:=moving_gsin G (P0.div_const 2)
  have C:=Real.continuous_sqrt.continuousAt.tendsto.comp (((A.pow 2).const_mul 16).const_add 1)
  convert C using 1
  · funext L
    unfold energy
    change _=√(1+16*(g L*sin ((P L/2)/g L))^2)
    rw [show P L/g L/2=(P L/2)/g L by ring]
    ring_nf
  · unfold bmnEnergy
    congr 2
    ring

theorem moving_bmn_amp{g P:ℕ→ℝ}{p:ℝ}(G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p)):
    Tendsto (fun L=>amplitude (g L) (P L/g L)) atTop (𝓝 (bmnAmp p)):=by
  have A:=((moving_gsin G (P0.div_const 2)).const_mul 4)
  have B:=(moving_bmn_energy G P0).const_add 1
  have C:=A.div B (by unfold bmnEnergy;positivity)
  convert C using 1
  · funext L
    unfold amplitude ρ
    simp only [Pi.div_apply]
    rw [show P L/g L/2=(P L/2)/g L by ring]
    ring
  · unfold bmnAmp
    congr 2
    ring

theorem moving_bmn_charge{g P:ℕ→ℝ}{p:ℝ}(G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p))(n:ℕ):
    Tendsto (fun L=>g L*chargeReal (g L) (P L/g L) n) atTop
      (𝓝 (p*bmnAmp p^(n+1))):=by
  have A:=(moving_bmn_amp G P0).pow (n+1)
  have H:Tendsto (fun L=>((n:ℝ)+1)*P L/2) atTop (𝓝 (((n:ℝ)+1)*p/2)):=(P0.const_mul ((n:ℝ)+1)).div_const 2
  have B:=((moving_gsin G H).const_mul 2).div_const ((n:ℝ)+1)
  have V:2*(((n:ℝ)+1)*p/2)/((n:ℝ)+1)=p:=by field_simp (disch:=positivity)
  rw [V] at B
  have T:=B.mul A
  convert T using 1
  funext L
  unfold chargeReal
  rw [show ((n:ℝ)+1)*(P L/g L/2)=(((n:ℝ)+1)*P L/2)/g L by ring]
  ring

#print axioms moving_bmn_charge
end AdS5CFT4.Perturbative.BES
