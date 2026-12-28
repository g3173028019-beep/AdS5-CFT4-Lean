import AdS5CFT4.Protected.BFWeightedBulk33

/-! Separated normalizable branch and actual local KG equation for the
independently evaluated BF33 response. At a boundary point away from
both insertions the z² log z source is truly zero; all differentiations
below use the original five-dimensional radial/Cartesian operator. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
open Real Filter Witten Witten.Contact Extreme
open scoped Topology

def boundaryShape(a b X:E4)(z:ℝ):ℝ:=
 1/(16*dist a b^4*(dist X a^2+z^2)*(dist X b^2+z^2))+
 z^2/(16*dist a b^2*(dist X a^2+z^2)^2*(dist X b^2+z^2)^2)

lemma actual_boundary_shape{z:ℝ}(hz:0<z)(a b X:E4):z^(-2:ℝ)*reduced33 a b z X=boundaryShape a b X z:=by
 unfold reduced33 boundaryShape Extreme.leg bulk genK
 norm_num [Real.rpow_neg_eq_inv_rpow,div_eq_mul_inv]
 field_simp [hz.ne']

theorem normalizable_response{a b X:E4}(hab:a≠b)(hxa:X≠a)(hxb:X≠b):
 Tendsto (fun z:ℝ=>z^(-2:ℝ)*reduced33 a b z X) (𝓝[>] 0)
 (𝓝 (1/(16*dist a b^4*dist X a^2*dist X b^2))) :=by
 have A:=dist_pos.mpr hab;have B:=dist_pos.mpr hxa;have C:=dist_pos.mpr hxb
 have H:ContinuousAt (boundaryShape a b X) 0:=by unfold boundaryShape;fun_prop (disch:=first | positivity | norm_num)
 have T:Tendsto (boundaryShape a b X) (𝓝[>] (0:ℝ)) (𝓝 (boundaryShape a b X 0)):=H.tendsto.mono_left nhdsWithin_le_nhds
 have E:∀ᶠ z:ℝ in 𝓝[>] 0,z^(-2:ℝ)*reduced33 a b z X=boundaryShape a b X z:=by
  filter_upwards [self_mem_nhdsWithin] with z hz using actual_boundary_shape hz a b X
 have Q:=T.congr' (E.mono (fun _ h=>h.symm))
 simpa [boundaryShape] using Q

theorem BF_log_source_zero{a b X:E4}(hab:a≠b)(hxa:X≠a)(hxb:X≠b):
 Tendsto (fun z:ℝ=>z^(-2:ℝ)*reduced33 a b z X/(Real.log z)) (𝓝[>] 0) (𝓝 0):=by
 have H:=normalizable_response hab hxa hxb
 have J:Tendsto (fun z:ℝ=>(Real.log z)⁻¹) (𝓝[>] 0) (𝓝 0):=tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
 simpa [div_eq_mul_inv] using H.mul J

lemma actual_lap_pair(r q:ℝ)(a b X:E4){z:ℝ}(hz:0<z):
 lap5 (fun w v=>leg r a w v*leg q b w v) z X=(r+q)*(r+q-4)*(leg r a z X*leg q b z X)-4*r*q*dist a b^2*(leg (r+1) a z X*leg (q+1) b z X):=by
 rw [lap_product _ _ _ _ (smooth_vert _ _ _ hz) (smooth_vert _ _ _ hz)
   (smooth_horiz _ _ _ hz) (smooth_horiz _ _ _ hz),lap_leg _ _ _ hz,lap_leg _ _ _ hz,cross_leg _ _ _ _ _ hz,Four.Derivative.dot_identity hz]
 simp only [Extreme.leg,bulk,←Four.Derivative.kpow hz];ring

lemma actual_lap_add(F G:ℝ→E4→ℝ)(z:ℝ)(X:E4)
 (HF:ContDiffAt ℝ 2 (fun t=>F t X) z)(HG:ContDiffAt ℝ 2 (fun t=>G t X) z)
 (HFh:∀i:Fin 4,ContDiffAt ℝ 2 (onLine F z X i) 0)(HGh:∀i:Fin 4,ContDiffAt ℝ 2 (onLine G z X i) 0):
 lap5 (fun w v=>F w v+G w v) z X=lap5 F z X+lap5 G z X:=by
 have one {f g:ℝ→ℝ}{t:ℝ}(hf:ContDiffAt ℝ 2 f t)(hg:ContDiffAt ℝ 2 g t):deriv (fun x=>f x+g x) t=deriv f t+deriv g t:=
  (hf.differentiableAt (by norm_num)).hasDerivAt.add (hg.differentiableAt (by norm_num)).hasDerivAt |>.deriv
 have two {f g:ℝ→ℝ}{t:ℝ}(hf:ContDiffAt ℝ 2 f t)(hg:ContDiffAt ℝ 2 g t):
   deriv (deriv (fun x=>f x+g x)) t=deriv (deriv f) t+deriv (deriv g) t:=by
   simpa [iteratedDeriv_succ,iteratedDeriv_one] using iteratedDeriv_fun_add hf hg
 unfold lap5
 rw [one HF HG,two HF HG]
 have E(i:Fin 4):deriv (deriv (onLine (fun w v=>F w v+G w v) z X i)) 0=deriv (deriv (onLine F z X i)) 0+deriv (deriv (onLine G z X i)) 0:=two (HFh i) (HGh i)
 simp_rw [E,Finset.sum_add_distrib]
 ring

/-- Both independent response terms solve the original BF equation with
the degree-three pair source, without inferring this from the contact
reduction. -/
theorem actual_BF_KG{a b:E4}(hab:a≠b)(z:ℝ)(hz:0<z)(X:E4):
 -lap5 (reduced33 a b) z X-4*reduced33 a b z X=leg 3 a z X*leg 3 b z X:=by
 let c1:ℝ:=(16*dist a b^4)⁻¹
 let c2:ℝ:=(16*dist a b^2)⁻¹
 let F:=fun w v=>c1*(leg 1 a w v*leg 1 b w v)
 let G:=fun w v=>c2*(leg 2 a w v*leg 2 b w v)
 have E:reduced33 a b=fun w v=>F w v+G w v:=by funext w v;unfold reduced33 F G c1 c2;ring
 rw [E,actual_lap_add F G z X]
 · unfold F G
   rw [MixedExchange.Bulk.actual_lap_scale,MixedExchange.Bulk.actual_lap_scale,actual_lap_pair _ _ _ _ _ hz,actual_lap_pair _ _ _ _ _ hz]
   norm_num;unfold c1 c2
   field_simp [(dist_pos.mpr hab).ne'];ring
 · exact contDiffAt_const.mul ((smooth_vert _ _ _ hz).mul (smooth_vert _ _ _ hz))
 · exact contDiffAt_const.mul ((smooth_vert _ _ _ hz).mul (smooth_vert _ _ _ hz))
 · intro i;exact contDiffAt_const.mul ((smooth_horiz _ _ _ hz i).mul (smooth_horiz _ _ _ hz i))
 · intro i;exact contDiffAt_const.mul ((smooth_horiz _ _ _ hz i).mul (smooth_horiz _ _ _ hz i))

#print axioms normalizable_response
#print axioms BF_log_source_zero
#print axioms actual_BF_KG
end AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
