import AdS5CFT4.Protected.ExtremalGreenVertex
/-! Reconstructed local mixed (2,p) scalar exchange inverse from the
actual Cartesian/radial KG differential operator. No bulk Green
uniqueness or extremal exchange continuation is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.Bulk
open Real Filter Extreme Witten Witten.Contact
open scoped Topology
def reduced(p:ℝ)(a b:E4)(z:ℝ)(X:E4):ℝ:=
 (4*(p-1)*dist a b^2)⁻¹*(Extreme.leg 1 a z X*Extreme.leg (p-1) b z X)
lemma actual_lap_scale(F:ℝ→E4→ℝ)(c z:ℝ)(X:E4):
 lap5 (fun w v=>c*F w v) z X=c*lap5 F z X:=by
 have one (f:ℝ→ℝ): deriv (fun t=>c*f t)=fun t=>c*deriv f t:=by
  funext t;simpa [iteratedDeriv_one] using (iteratedDeriv_const_mul_field (n:=1) (x:=t) c f)
 unfold lap5 onLine;simp_rw [one,←Finset.mul_sum];ring
theorem unit_KG {p z:ℝ}(hp:1<p)(hz:0<z)(X:E4){a b:E4}(hab:a≠b):
 -lap5 (reduced p a b) z X+p*(p-4)*reduced p a b z X=Extreme.leg 2 a z X*Extreme.leg p b z X:=by
 unfold reduced
 rw [actual_lap_scale,lap_product _ _ _ _ (smooth_vert _ _ _ hz) (smooth_vert _ _ _ hz)
  (smooth_horiz _ _ _ hz) (smooth_horiz _ _ _ hz),lap_leg _ _ _ hz,lap_leg _ _ _ hz,cross_leg _ _ _ _ _ hz,Four.Derivative.dot_identity hz]
 simp only [Extreme.leg,bulk,←Four.Derivative.kpow hz]
 rw [show (p-1+1)=p by ring,show (1:ℝ)+1=2 by norm_num]
 field_simp [(dist_pos.mpr hab).ne',sub_ne_zero.mpr hp.ne'];ring
theorem response {p:ℝ}(hp:1<p)(X:E4){a b:E4}(ab:a≠b)(xa:X≠a)(xb:X≠b):
 Tendsto (fun z:ℝ=>z^(-p)*reduced p a b z X) (𝓝[>] 0)
 (𝓝 ((4*(p-1)*dist a b^2)⁻¹*(dist X a^2)^(-1:ℝ)*(dist X b^2)^(-(p-1)))):=by
 let B:=fun z:ℝ=>(4*(p-1)*dist a b^2)⁻¹*(dist X a^2+z^2)^(-1:ℝ)*(dist X b^2+z^2)^(-(p-1))
 have e:(fun z:ℝ=>z^(-p)*reduced p a b z X)=ᶠ[𝓝[>] (0:ℝ)] B:=by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz:0<z:=hz
  have h₁:z^(1:ℝ)*z^(p-1)=z^p:=by rw [←rpow_add hz];congr 1;ring
  have h₂:z^(-p)*z^p=1:=by rw [←rpow_add hz,neg_add_cancel,rpow_zero]
  unfold reduced Extreme.leg bulk genK B
  change z^(-p)*((4*(p-1)*dist a b^2)⁻¹*(1*z^(1:ℝ)*(dist X a^2+z^2)^(-1:ℝ)*(1*z^(p-1)*(dist X b^2+z^2)^(-(p-1)))))=_
  calc _=(z^(-p)*(z^(1:ℝ)*z^(p-1)))*((4*(p-1)*dist a b^2)⁻¹*(dist X a^2+z^2)^(-1:ℝ)*(dist X b^2+z^2)^(-(p-1))):=by ring
       _=_:=by rw [h₁,h₂,one_mul]
 have ha:0<dist X a:=dist_pos.mpr xa
 have hb:0<dist X b:=dist_pos.mpr xb
 have h:ContinuousAt B 0:=by
  unfold B;fun_prop (disch:=first | left;positivity | positivity)
 have T: Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (B 0)):=h.tendsto.mono_left nhdsWithin_le_nhds
 have U:=T.congr' e.symm
 simpa [B] using U

end AdS5CFT4.Protected.MixedExchange.Bulk
#print axioms AdS5CFT4.Protected.MixedExchange.Bulk.unit_KG
#print axioms AdS5CFT4.Protected.MixedExchange.Bulk.response
