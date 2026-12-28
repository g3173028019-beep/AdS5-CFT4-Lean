import AdS5CFT4.Gauge.HTLAngular
/-! Real angular integrations of the physical analytic frequency tensor.
The polar transverse weight (1−u²)/2 is the actual azimuth average of
v_x². The exact rational division of u² by (ω−ku)² reduces this weight
to the two independently checked polar primitives. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open MeasureTheory Set Filter
open scoped Interval
theorem av_add {f g:ℝ→ℂ}(F:Continuous f)(G:Continuous g):av (fun u=>f u+g u)=av f+av g:=by
  unfold av;rw [intervalIntegral.integral_add (F.intervalIntegrable ..) (G.intervalIntegrable ..)];ring

theorem av_sub {f g:ℝ→ℂ}(F:Continuous f)(G:Continuous g):av (fun u=>f u-g u)=av f-av g:=by
  unfold av;rw [intervalIntegral.integral_sub (F.intervalIntegrable ..) (G.intervalIntegrable ..)];ring

theorem av_mul (c:ℂ)(f:ℝ→ℂ):av (fun u=>c*f u)=c*av f:=by unfold av;rw [intervalIntegral.integral_const_mul];ring

theorem av_const(c:ℂ):av (fun _:ℝ=>c)=c:=by unfold av;rw [intervalIntegral.integral_const];norm_num <;>ring

def timeAngular(ω:ℂ)(k:ℝ):ℂ:=av (fun u=>raw (wave ω k) (velocity u 0) 0 0)
def preTrans(ω:ℂ)(k:ℝ):ℝ→ℂ:=fun u=>((1:ℂ)-(u:ℂ)^2)*((denom ω k u)⁻¹)^2
def transAngular(ω:ℂ)(k:ℝ):ℂ:=av (fun u=> (ω^2-(k:ℂ)^2)/2*preTrans ω k u-1)

theorem time_exact {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):timeAngular ω k=2*(1-ω*R0 ω k):=by
  unfold timeAngular
  have E(u:ℝ):raw (wave ω k) (velocity u 0) 0 0=
    (ω^2-(k:ℂ)^2)*((denom ω k u)⁻¹)^2-2*ω*(denom ω k u)⁻¹+1:=by
    rw [actual_time ω k u 0 (denominator_nonzero p k u)];ring
  simp_rw [E]
  have C:=cres p k
  have F:Continuous (fun u=>(ω^2-(k:ℂ)^2)*((denom ω k u)⁻¹)^2):=continuous_const.mul (C.pow 2)
  have G:Continuous (fun u=>2*ω*(denom ω k u)⁻¹):=continuous_const.mul C
  rw [av_add (f:=fun u=>(ω^2-(k:ℂ)^2)*((denom ω k u)⁻¹)^2-2*ω*(denom ω k u)⁻¹) (g:=fun _=>1) (F.sub G) continuous_const,
    av_sub F G,av_mul,av_mul,av_const,←R2,←R0,r2_exact p kp]
  have A:ω+(k:ℂ)≠0:=by simpa [denom] using denominator_nonzero p k (-1)
  have B:ω-(k:ℂ)≠0:=by simpa [denom] using denominator_nonzero p k 1
  have H:ω^2-(k:ℂ)^2≠0:=by rw [show ω^2-(k:ℂ)^2=(ω+(k:ℂ))*(ω-(k:ℂ)) by ring];exact mul_ne_zero A B
  field_simp [H];ring

theorem uz_identity {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):
    av (fun u=>(u:ℂ)*(denom ω k u)⁻¹)=(ω*R0 ω k-1)/(k:ℂ):=by
  have E(u:ℝ):(u:ℂ)*(denom ω k u)⁻¹=(k:ℂ)⁻¹*(ω*(denom ω k u)⁻¹-1):=by
    field_simp [denominator_nonzero p k u,Complex.ofReal_ne_zero.mpr kp.ne'];unfold denom;ring
  simp_rw [E]
  rw [av_mul,av_sub (f:=fun u=>ω*(denom ω k u)⁻¹) (g:=fun _=>1) (continuous_const.mul (cres p k)) continuous_const,av_mul,av_const,←R0];ring

theorem preTrans_exact {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):av (preTrans ω k)=2*(ω*R0 ω k-1)/(k:ℂ)^2:=by
  have H:(k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr kp.ne'
  have E(u:ℝ):preTrans ω k u=(1-ω^2/(k:ℂ)^2)*((denom ω k u)⁻¹)^2+
      (2*ω/(k:ℂ)^2)*(denom ω k u)⁻¹-1/(k:ℂ)^2:=by
    unfold preTrans
    field_simp [H,denominator_nonzero p k u]
    unfold denom;ring
  rw [funext E]
  have C:=cres p k
  have F:Continuous (fun u=>(1-ω^2/(k:ℂ)^2)*((denom ω k u)⁻¹)^2):=continuous_const.mul (C.pow 2)
  have G:Continuous (fun u=>(2*ω/(k:ℂ)^2)*(denom ω k u)⁻¹):=continuous_const.mul C
  rw [av_sub (f:=fun u=>(1-ω^2/(k:ℂ)^2)*((denom ω k u)⁻¹)^2+(2*ω/(k:ℂ)^2)*(denom ω k u)⁻¹)
    (g:=fun _=>1/(k:ℂ)^2) (F.add G) continuous_const,av_add F G,av_mul,av_mul,av_const,←R2,←R0,r2_exact p kp]
  have A:ω+(k:ℂ)≠0:=by simpa [denom] using denominator_nonzero p k (-1)
  have B:ω-(k:ℂ)≠0:=by simpa [denom] using denominator_nonzero p k 1
  have K:ω^2-(k:ℂ)^2≠0:=by rw [show ω^2-(k:ℂ)^2=(ω+(k:ℂ))*(ω-(k:ℂ)) by ring];exact mul_ne_zero A B
  field_simp [H,K];ring

theorem trans_exact {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):
    transAngular ω k= ((ω^2-(k:ℂ)^2)/(k:ℂ)^2)*(ω*R0 ω k-1)-1:=by
  have C:Continuous (preTrans ω k):=by unfold preTrans;exact (continuous_const.sub (Complex.continuous_ofReal.pow 2)).mul ((cres p k).pow 2)
  unfold transAngular
  rw [av_sub (f:=fun u=>(ω^2-(k:ℂ)^2)/2*preTrans ω k u) (g:=fun _=>1) (continuous_const.mul C) continuous_const,av_mul,av_const,preTrans_exact p kp]
  ring
#print axioms time_exact
#print axioms preTrans_exact
#print axioms trans_exact
end AdS5CFT4.Gauge.HTL
