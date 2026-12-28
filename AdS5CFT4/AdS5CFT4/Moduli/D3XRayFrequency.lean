import AdS5CFT4.Moduli.D3XRayPhysical
noncomputable section
namespace AdS5CFT4.Moduli.Multi.XRay
open Real Set Filter MeasureTheory
open scoped Interval Topology InnerProductSpace
lemma projected_line_regular{N:ℕ}(P:Fin N→D3Transverse)(x u:D3Transverse)(un:‖u‖=1)
 (reg:∀j,perp u (x-P j)≠0)(t:ℝ):x+t • u∉Set.range P:=by
 rintro ⟨j,e⟩
 have E:x+t • u-P j=(x-P j)+t • u:=by abel
 rw [←e,sub_self] at E
 have H:=true_line_sq un (x-P j) t
 rw [←E,norm_zero] at H
 nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (reg j)),sq_nonneg (t+inner ℝ (x-P j) u)]

def finiteResponse{N:ℕ}(α h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(R q:ℝ):ℝ:=
 F1Endpoint.physicalResponse α h P Q (x-R • u) ((2*R) • u) q
theorem actual_cutoff_frequency{N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)(α:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
 (hQ:∀j,0<Q j)(x u:D3Transverse)(un:‖u‖=1)(reg:∀j,perp u (x-P j)≠0){R:ℝ}(Rp:0<R):
 Tendsto (fun q:ℝ=>finiteResponse α h P Q x u R q/q-(stringTension α/2)*(2*R*h)) (𝓝[>]0)
 (𝓝 (cutInertia α h P Q x u R)):=by
 have U:u≠0:=by intro e;rw [e,norm_zero] at un;norm_num at un
 have V:(2*R) • u≠0:=smul_ne_zero (by positivity:(2*R:ℝ)≠0) U
 have W(t:ℝ):x-R • u+t • ((2*R) • u)=x+(2*R*t+(-R)) • u:=by
  rw [smul_smul,add_smul,neg_smul,mul_comm t];abel
 have G:∀t∈Icc (0:ℝ) 1,x-R • u+t • ((2*R) • u)∉Set.range P:=by
  intro t ht;rw [W];exact projected_line_regular P x u un reg _
 have J:=F1Endpoint.actual_D3_inertial_readout Np h0 α P Q hQ (x-R • u) ((2*R) • u) V G
 rw [mul_assoc,actual_segment_readout h P Q x u un Rp] at J
 have I:Integrable (lineExcess h P Q x u):=(actual_xray h P Q x u un reg).1
 have E:(∫t in -R..R,multiWarp h P Q (x+t • u))=(∫t in -R..R,lineExcess h P Q x u t)+2*R*h:=by
  calc
   _=∫t in -R..R,lineExcess h P Q x u t+h:=by
    apply intervalIntegral.integral_congr;intro t ht;unfold lineExcess;ring
   _=_:=by rw [intervalIntegral.integral_add (I.intervalIntegrable) (intervalIntegrable_const),intervalIntegral.integral_const,smul_eq_mul];ring
 rw [E] at J
 have L:=J.sub_const ((stringTension α/2)*(2*R*h))
 have C:(stringTension α/2)*((∫t in -R..R,lineExcess h P Q x u t)+2*R*h)-(stringTension α/2)*(2*R*h)=cutInertia α h P Q x u R:=by
  unfold cutInertia;ring
 rw [C] at L
 exact L
#print axioms projected_line_regular
#print axioms actual_cutoff_frequency
end AdS5CFT4.Moduli.Multi.XRay
