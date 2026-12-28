import AdS5CFT4.Moduli.D3ProbeQuartic

/-! Genuine sixth-order weak-field/slow-velocity limits of the original
DBI + parallel RR potential. Both signs are treated with the actual
Lorentzian subluminal neighbourhood; no formal Taylor series is integrated. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Real Filter Set
open scoped Topology

theorem signed_sextic {h:ℝ}(hh:0<h)(T k σ:ℝ):
    Tendsto (fun b:ℝ=>(T/h*(1-sqrt (1+σ*h*(k*b)^2))+
      T*σ*(k*b)^2/2-T*h*σ^2*(k*b)^4/8)/b^6)
      (𝓝[≠] 0) (𝓝 (-T*h^2*σ^3*k^6/16)):=by
  let g:=fun b:ℝ=>-T*h^2*σ^3*k^6*(sqrt (1+σ*h*(k*b)^2)+3)/
    (8*(1+sqrt (1+σ*h*(k*b)^2))^3)
  have n:∀ᶠ b in 𝓝 (0:ℝ),0<1+σ*h*(k*b)^2:=
    (show ContinuousAt (fun b:ℝ=>1+σ*h*(k*b)^2) 0 by fun_prop)
      (Ioi_mem_nhds (show 0<1+σ*h*(k*(0:ℝ))^2 by simp))
  have cg:ContinuousAt g 0:=by unfold g;fun_prop (disch:=positivity)
  have g0:g 0= -T*h^2*σ^3*k^6/16:=by simp [g];ring
  rw [←g0]
  apply cg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,(show 𝓝[≠](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds) n] with b hb hp
  have nz:b≠0:=hb
  let w:=sqrt (1+σ*h*(k*b)^2)
  have wp:0≤w:=sqrt_nonneg _
  have hs:w^2=1+σ*h*(k*b)^2:=sq_sqrt hp.le
  have den:1+w≠0:=by positivity
  have q:1-w+σ*h*(k*b)^2/2-(σ*h*(k*b)^2)^2/8=
      -(σ*h*(k*b)^2)^3*(w+3)/(8*(1+w)^3):=by
    rw [show σ*h*(k*b)^2=w^2-1 by linarith]
    field_simp [den] <;> ring
  change -T*h^2*σ^3*k^6*(w+3)/(8*(1+w)^3)=_
  rw [show T/h*(1-w)+T*σ*(k*b)^2/2-T*h*σ^2*(k*b)^4/8=
    T/h*(1-w+σ*h*(k*b)^2/2-(σ*h*(k*b)^2)^2/8) by field_simp <;> ring,q]
  field_simp [den,nz,hh.ne'] <;> ring

theorem true_flat_sextic {h:ℝ}(hh:0<h)(T k:ℝ):
    Tendsto (fun b:ℝ=>(magLag T h (k*b)-magLag T 1 (k*b)-T*(h-1)*k^4*b^4/8)/b^6)
        (𝓝[≠]0) (𝓝 (-T*(h^2-1)*k^6/16)) ∧
    Tendsto (fun b:ℝ=>(velLag T h (k*b)-velLag T 1 (k*b)-T*(h-1)*k^4*b^4/8)/b^6)
        (𝓝[≠]0) (𝓝 (T*(h^2-1)*k^6/16)):=by
  have A:=(signed_sextic hh T k 1).sub (signed_sextic (by norm_num:0<(1:ℝ)) T k 1)
  have B:=(signed_sextic hh T k (-1)).sub (signed_sextic (by norm_num:0<(1:ℝ)) T k (-1))
  constructor
  · convert A using 1
    · funext b
      rw [(lagrangians hh ..).1,(lagrangians (by norm_num:0<(1:ℝ)) ..).1]
      simp only [Pi.sub_apply,one_mul,div_one,one_pow,mul_one];ring
    · ring
  · convert B using 1
    · funext b
      rw [(lagrangians hh ..).2,(lagrangians (by norm_num:0<(1:ℝ)) ..).2]
      simp only [Pi.sub_apply,neg_one_mul,div_one,one_pow,mul_one,neg_one_sq];ring
    · ring

#print axioms signed_sextic
#print axioms true_flat_sextic
end AdS5CFT4.Moduli.Probe4
