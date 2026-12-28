import AdS5CFT4.Gauge.VaidyaBallHemisphere
import AdS5CFT4.Gauge.ThermalBallTrial
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! The genuine Lorentzian ball deformation in EF coordinates. Let
w=mV, h=mH so z=ρt, r=ρ ang(t), ρ=R exp w and Schwarzschild
vacuum-time T=tb+h, v=T−z. The true pullback has dr²+dz²−dT² plus
the mass term μ(v)z⁴(dT−dz)². At zero mass both radial and temporal
shape derivatives enter quadratically, so the fixed-embedding
first mass coefficient is independent of such a deformation at
each true interior point where the profile is continuous.
No global Lorentzian HRT minima/existence are assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Ball
open Real Filter Set Matrix
open scoped Topology
open AdS5CFT4.Gauge.ThermalBall
open AdS5CFT4.Gauge.Vaidya
theorem ef_pullback {L z:ℝ} (lp:0<L) (zp:0<z) (M dr dz dT:ℝ):
    (-f L M (L^2/z))*(dT-dz)^2+2*(dT-dz)*(-L^2/z^2*dz)+(L^2/z)^2/L^2*dr^2=
      L^2/z^2*(dr^2+dz^2-dT^2+M/L^8*z^4*(dT-dz)^2):=by
  unfold f
  field_simp [lp.ne',zp.ne'] <;>ring
def deformedG (R m t w e hD p:ℝ):ℝ:=
  1+(ang t)^2*(e^2-(hD/(R*exp w))^2)+
    (ang t)^2*m*exp (4*w)*t^4*p*(hD/(R*exp w)-(1+t*e))^2
theorem deformed_radial_pullback {L R t w e hD m p:ℝ} (lp:0<L) (rp:0<R) (ht:t∈Ioo (0:ℝ) 1):
    let ρ:=R*exp w
    let dρ:=ρ*(e*ang t-t/ang t)
    let dz:=ρ*(1+t*e)
    (-f L (m*L^8/R^4*p) (L^2/(ρ*t)))*(hD-dz)^2+
      2*(hD-dz)*(-L^2/(ρ*t)^2*dz)+(L^2/(ρ*t))^2/L^2*dρ^2=
      L^2/t^2/(ang t)^2*deformedG R m t w e hD p:=by
  intro ρ dρ dz
  have ρp:0<ρ:=by unfold ρ;positivity
  have zp:0<ρ*t:=mul_pos ρp ht.1
  rw [ef_pullback lp zp]
  have A:=ang_sq ht
  have a0:ang t≠0:=(ang_pos ht).ne'
  have E:exp (4*w)=(exp w)^4:=by rw [←exp_natCast_mul];norm_num
  unfold dρ dz ρ
  unfold deformedG
  rw [E]
  field_simp [lp.ne',rp.ne',ht.1.ne',a0,(exp_pos w).ne']
  ring_nf
  all_goals try (rw [show t^2=1-(ang t)^2 by linarith] <;>ring)
def deformedDensity (R m t w e hD p:ℝ):ℝ:=angularWeight t*sqrt (deformedG R m t w e hD p)
def deformedGram (L R m t w e hD p:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  Matrix.diagonal ![L^2/t^2/(ang t)^2*deformedG R m t w e hD p,
    L^2/t^2*(ang t)^2,L^2/t^2*(ang t)^2]
theorem deformed_actual_area {L R m t w e hD p:ℝ} (lp:0<L) (ht:t∈Ioo (0:ℝ) 1)
    (hG:0≤deformedG R m t w e hD p):
    sqrt (deformedGram L R m t w e hD p).det=L^3*deformedDensity R m t w e hD p:=by
  rw [deformedGram,Matrix.det_diagonal,Fin.prod_univ_three]
  norm_num
  unfold deformedDensity angularWeight
  apply (sqrt_eq_iff_eq_sq (by positivity [(ang_pos ht).le,ht.1]) (by positivity [(ang_pos ht).le,ht.1])).mpr
  rw [mul_pow,mul_pow,sq_sqrt hG]
  field_simp [ht.1.ne',(ang_pos ht).ne'] <;>ring
theorem deformed_embedding_jets {R tb t e hd:ℝ} {w h:ℝ→ℝ} (ht:t∈Ioo (0:ℝ) 1)
    (W:HasDerivAt w e t) (H:HasDerivAt h hd t):
    HasDerivAt (radialCoord R w) (radius R w t*(e*ang t-t/ang t)) t ∧
    HasDerivAt (depthCoord R w) (radius R w t*(1+t*e)) t ∧
    HasDerivAt (fun s=>tb+h s-depthCoord R w s) (hd-radius R w t*(1+t*e)) t:=by
  exact ⟨radial_jet ht W,depth_jet W,(H.const_add tb).fun_sub (depth_jet W)⟩
def deformedV (tb R m t v h:ℝ):ℝ:=tb+m*h-R*exp (m*v)*t
def coefficient (tb R t v d h hd:ℝ) (p:ℝ→ℝ) (m:ℝ):ℝ:=
  (ang t)^2*(m*(d^2-(hd/(R*exp (m*v)))^2)+
    exp (4*m*v)*t^4*p (deformedV tb R m t v h)*(m*hd/(R*exp (m*v))-(1+t*(m*d)))^2)
theorem deformed_identity {R:ℝ} (rp:0<R) (tb t v d h hd:ℝ) (p:ℝ→ℝ) (m:ℝ):
    deformedG R m t (m*v) (m*d) (m*hd) (p (deformedV tb R m t v h))=
      1+m*coefficient tb R t v d h hd p m:=by
  unfold deformedG coefficient
  rw [show 4*(m*v)=4*m*v by ring]
  ring
theorem coefficient_cont {R:ℝ} (rp:0<R) (tb t v d h hd:ℝ) {p:ℝ→ℝ}
    (P:ContinuousAt p (vCoord tb R t)):
    ContinuousAt (coefficient tb R t v d h hd p) 0:=by
  have V:Continuous (fun m:ℝ=>deformedV tb R m t v h):=by unfold deformedV;fun_prop
  have P':ContinuousAt p (deformedV tb R 0 t v h):=by
    simpa [deformedV,vCoord] using P
  let F:ℝ→ℝ:=fun m=>deformedV tb R m t v h
  have F0:ContinuousAt F 0:=V.continuousAt
  have P0:ContinuousAt p (F 0):=P'
  have Q:ContinuousAt (fun m:ℝ=>p (deformedV tb R m t v h)) 0:=P0.comp F0
  have A:ContinuousAt (fun m:ℝ=>R*exp (m*v)) 0:=by fun_prop
  have A0:R*exp (0*v)≠0:=by positivity
  have D:ContinuousAt (fun m:ℝ=>hd/(R*exp (m*v))) 0:=continuousAt_const.div A A0
  have B:ContinuousAt (fun m:ℝ=>m*hd/(R*exp (m*v))) 0:=
    (continuous_id.continuousAt.mul continuousAt_const).div A A0
  have E:ContinuousAt (fun m:ℝ=>exp (4*m*v)) 0:=by fun_prop
  have K:ContinuousAt (fun m:ℝ=>1+t*(m*d)) 0:=by fun_prop
  unfold coefficient
  exact continuousAt_const.mul
    ((continuous_id.continuousAt.mul (continuousAt_const.sub (D.pow 2))).add
      ((((E.mul continuousAt_const).mul Q).mul ((B.sub K).pow 2))))
theorem deformed_linear_density {R:ℝ} (rp:0<R) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1)
    (tb v d h hd:ℝ) {p:ℝ→ℝ} (P:ContinuousAt p (vCoord tb R t)):
    Tendsto (fun m:ℝ=>(deformedDensity R m t (m*v) (m*d) (m*hd) (p (deformedV tb R m t v h))-angularWeight t)/m)
      (𝓝[>] (0:ℝ)) (𝓝 (ThermalBall.firstDensity t*p (vCoord tb R t))) :=by
  let C:=coefficient tb R t v d h hd p
  have H:ContinuousAt C 0:=coefficient_cont rp tb t v d h hd P
  have C0:C 0=linCoeff t*p (vCoord tb R t):=by
    unfold C coefficient deformedV vCoord linCoeff
    rw [ang_sq ht]
    norm_num
    ring
  have Q:ContinuousAt (fun m:ℝ=>1+m*C m) 0:=continuousAt_const.add (continuous_id.continuousAt.mul H)
  have near:∀ᶠ m:ℝ in 𝓝[>] (0:ℝ),0<1+m*C m:=by
    have T:Tendsto (fun m:ℝ=>1+m*C m) (𝓝[>] (0:ℝ)) (𝓝 1):=by simpa using Q.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact T.eventually (Ioi_mem_nhds zero_lt_one)
  have S:ContinuousAt (fun m:ℝ=>angularWeight t*C m/(sqrt (1+m*C m)+1)) 0:=
    (continuousAt_const.mul H).div (Q.sqrt.add continuousAt_const) (by change sqrt (1+0*C 0)+1≠0;positivity)
  have V:Tendsto (fun m:ℝ=>angularWeight t*C m/(sqrt (1+m*C m)+1)) (𝓝[>] (0:ℝ))
    (𝓝 (ThermalBall.firstDensity t*p (vCoord tb R t))):=by
    have E:angularWeight t*C 0/(sqrt (1+0*C 0)+1)=ThermalBall.firstDensity t*p (vCoord tb R t):=by
      rw [C0];unfold ThermalBall.firstDensity;norm_num <;> ring
    exact E ▸ S.tendsto.mono_left nhdsWithin_le_nhds
  apply V.congr'
  filter_upwards [near,self_mem_nhdsWithin] with m hm0 hm
  have mp:0<m:=hm
  unfold deformedDensity
  rw [deformed_identity rp]
  let s:=sqrt (1+m*C m)
  have a:s^2=1+m*C m:=sq_sqrt hm0.le
  have sp:s+1≠0:=by unfold s;positivity
  change angularWeight t*C m/(s+1)=(angularWeight t*s-angularWeight t)/m
  field_simp [mp.ne',sp]
  linear_combination -angularWeight t*a
#print axioms ef_pullback
#print axioms deformed_radial_pullback
#print axioms deformed_actual_area
#print axioms deformed_embedding_jets
#print axioms deformed_linear_density
end AdS5CFT4.Gauge.Vaidya.Ball

