import AdS5CFT4.Moduli.RenyiRebuiltFreeModes
/-! Further restored ordinary-branch nonlinear Rényi response, and the
independently measured zero-coupling comparison. All statements apply to
uncondensed Einstein or the designated free edge scheme. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
theorem refined {q:ℝ}(qp:0<q):
    q^2*deriv (fun n=>(n-1)/n*ratio n) q=H q^3:=by
  have x:=hasDerivAt_id q
  have d:=(((x.sub_const 1).div x qp.ne')).mul (ratio_derivative qp)
  have D:=d.deriv
  change deriv (fun n=>(n-1)/n*ratio n) q=_ at D
  rw [D]
  let h:=H q
  have P:0<h:=hpos qp
  have n:2*h^2-1≠0:=(nonextreme qp).ne'
  have e:q=h/(2*h^2-1):=(eq_div_iff n).mpr (smooth_eq qp)
  have m:4*q*h-1≠0:=(hor_denom qp).ne'
  change q^2*((1*q-(q-1)*1)/q^2*ratioH h+(q-1)/q*(pd h*(-(2*h^2-1)/(4*q*h-1))))=h^3
  unfold ratioH pd;rw [e]
  have n':-1+h^2*2≠0:=by rwa [show -1+h^2*2=2*h^2-1 by ring]
  have a:4*(h/(2*h^2-1))*h-1=(2*h^2+1)/(2*h^2-1):=by field_simp [n,n'] <;>ring_nf <;>field_simp [n,n'] <;>ring
  rw [a]
  have nn:2*h+1≠0:=by positivity
  have nz:2*h^2+1≠0:=by positivity
  field_simp [P.ne',n,n',nn,nz] <;>ring_nf <;>field_simp [P.ne',n,n',nn,nz] <;>ring
theorem hor_second:HasDerivAt (deriv H) (20/27) 1:=by
  have h:deriv H =ᶠ[𝓝 1] Hd:=by
    filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with q qp;exact (hor_jet qp).deriv
  have D:HasDerivAt H (-(1/3:ℝ)) 1:=dH
  have C:=hasDerivAt_id (1:ℝ)
  have a:=(((D.pow 2).const_mul 2).sub_const 1).neg
  have b:=(((C.mul D).const_mul 4).sub_const 1)
  have j:=a.div b (by norm_num [one])
  have F:Hd=(-fun x:ℝ=>2*(H^2) x-1)/(fun x:ℝ=>4*((id:ℝ→ℝ)*H) x-1):=by
    funext x;unfold Hd;simp [Pi.div_apply,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply] <;>ring
  rw [F] at h
  apply (j.congr_of_eventuallyEq h).congr_deriv
  norm_num [one,Pi.mul_apply,Pi.pow_apply]
theorem pd_second:HasDerivAt pd (5/3) 1:=by
  let x:=hasDerivAt_id (1:ℝ)
  have a:=(((((x.pow 4).const_mul 6).add ((x.pow 3).const_mul 8)).add ((x.pow 2).const_mul 7)).add (x.const_mul 4)).add_const 2
  have b:=((((x.const_mul 2).add_const 1).pow 2).const_mul 2)
  unfold pd;apply (a.div b (by norm_num)).congr_deriv
  norm_num
theorem strong_second:HasDerivAt (deriv ratio) (35/27) 1:=by
  have e:deriv ratio =ᶠ[𝓝 1] fun q=>pd (H q)*deriv H q:=by
    filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with q qp
    rw [(ratio_derivative qp).deriv,(hor_jet qp).deriv]
  have D:=dH
  have J:HasDerivAt pd (5/3) (H 1):=by simpa [one] using pd_second
  have A:HasDerivAt (fun q=>pd (H q)) ((5/3)*(-(1/3))) 1:=J.comp 1 D
  have B:=A.mul hor_second
  apply (B.congr_of_eventuallyEq e).congr_deriv
  norm_num [pd,one,dH.deriv]
theorem free_second:HasDerivAt (deriv edgeRestored) (4/3) 1:=by
  let V:=fun q:ℝ=> -(7/q^2+2/q^3+3/q^4)/24
  have e:deriv edgeRestored =ᶠ[𝓝 1] V:=by
    filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with q qp
    have x:=hasDerivAt_id q
    have a:=(((x.add_const 1).mul (((x.pow 2).const_mul 7).add_const 1)).div ((x.pow 3).const_mul 24) (by dsimp;positivity)).add_const (1/3)
    unfold edgeRestored propagating V
    have D:=a.deriv
    change deriv (fun q=>(q+1)*(7*q^2+1)/(24*q^3)+1/3) q=_ at D
    rw [D];dsimp;field_simp [qp.ne'] <;>ring
  have x:=hasDerivAt_id (1:ℝ)
  have a:=(hasDerivAt_const (1:ℝ) 7).div (x.pow 2) (by norm_num)
  have b:=(hasDerivAt_const (1:ℝ) 2).div (x.pow 3) (by norm_num)
  have c:=(hasDerivAt_const (1:ℝ) 3).div (x.pow 4) (by norm_num)
  have t:=(((a.add b).add c).neg).div_const 24
  apply (t.congr_of_eventuallyEq e).congr_deriv
  norm_num
theorem lowT_radius:Tendsto H atTop (𝓝 (1/sqrt 2)):=by
  let p:=fun t:ℝ=>(t+sqrt (t^2+8))/4
  have C:Continuous p:=by unfold p;fun_prop
  have z:p 0=1/sqrt 2:=by
    norm_num [p];rw [show sqrt (8:ℝ)=2*sqrt 2 by rw [show (8:ℝ)=4*2 by norm_num,sqrt_mul (by norm_num),show sqrt (4:ℝ)=2 by norm_num]]
    field_simp [show sqrt (2:ℝ)≠0 by positivity]
    rw [sq_sqrt (by norm_num :0≤(2:ℝ))] <;>norm_num
  have h:=C.continuousAt (x:=0).tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun q:ℝ=>q⁻¹) atTop (𝓝 0))
  rw [z] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with q qp
  change (q⁻¹+sqrt (q⁻¹^2+8))/4=H q
  have d:1+8*q^2=q^2*(q⁻¹^2+8):=by field_simp [qp.ne'] <;>ring
  unfold H;rw [d,sqrt_mul (sq_nonneg _),sqrt_sq qp.le];field_simp [qp.ne'] <;>ring
theorem lowT_ratio:Tendsto ratio atTop (𝓝 (5/8)):=by
  have c:ContinuousAt ratioH (1/sqrt (2:ℝ)):=by unfold ratioH;fun_prop (disch:=positivity)
  have h:=c.tendsto.comp lowT_radius
  have e:ratioH (1/sqrt 2)=5/8:=by
    have j:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
    unfold ratioH;field_simp [show sqrt (2:ℝ)≠0 by positivity,show 2*(1/√(2:ℝ))+1≠0 by positivity]
    nlinarith only [j,congrArg (fun t:ℝ=>sqrt 2*t) j,congrArg (fun t:ℝ=>t^2) j]
  rw [e] at h;exact h
theorem highT_free:Tendsto (fun q=>q^3*edgeRestored q) (𝓝[>] 0) (𝓝 (1/24)):=by
  have c:ContinuousAt (fun q:ℝ=>(q+1)*(7*q^2+1)/24+q^3/3) 0:=by fun_prop
  have h:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with q (qp:0<q)
  unfold edgeRestored propagating;field_simp [qp.ne'] <;>ring
#print axioms refined
#print axioms strong_second
#print axioms free_second
#print axioms lowT_ratio
end AdS5CFT4.Moduli.RenyiRebuilt
