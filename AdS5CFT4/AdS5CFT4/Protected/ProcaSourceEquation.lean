import AdS5CFT4.Protected.ProcaSourceScale
/-! Actual Proca equation ∂ₘ(z⁻¹Fₘⱼ)=m² z⁻³ Aⱼ on the massive
bulk-to-boundary field for Δ=n+3. The contribution of the derivative
of the scalar scale is computed in every coordinate, not only in the
boundary transverse radial sector. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ProcaSource
open Real Filter VectorExchange MaxwellSource
open scoped Topology
private lemma contraction {p a:V}(ha:a 0=0)(i j:Five):
 (∑ m:Five,(p m-a m)*numerF p a m j i)=Q p a*((p i-a i)*del j 0-p 0*del j i):=by
 let X:V:=p-a
 have hx:X 0=p 0:=by simp [X,ha]
 have q:(∑ m:Five,X m^2)=Q p a:=rfl
 have pick (l:Five):(∑ m:Five,X m*del m l)=X l:=by simp [del]
 have d:(∑ m:Five,X m*det2 m j i)=p 0*del j i-X i*del j 0:=by
   simp only [det2,mul_sub,Finset.sum_sub_distrib]
   simp_rw [show ∀ m:Five,X m*(del m 0*del j i)=X m*del m 0*del j i by intro;ring,
     show ∀ m:Five,X m*(del j 0*del m i)=X m*del m i*del j 0 by intro;ring]
   rw [←Finset.sum_mul,←Finset.sum_mul,pick,pick,hx]
 have e:(∑ m:Five,X m*y0 X m j)=p 0*X j-del j 0*Q p a:=by
   simp only [y0,mul_sub,Finset.sum_sub_distrib]
   simp_rw [show ∀ m:Five,X m*(del m 0*X j)=X m*del m 0*X j by intro;ring,
    show ∀ m:Five,X m*(del j 0*X m)=del j 0*X m^2 by intro;ring]
   rw [←Finset.sum_mul,pick,hx,←Finset.mul_sum,q]
 have f:(∑ m:Five,X m*mix X m j i)=Q p a*del j i-X j*X i:=by
   simp only [mix,mul_sub,Finset.sum_sub_distrib]
   simp_rw [show ∀ m:Five,X m*(X m*del j i)=X m^2*del j i by intro;ring,
     show ∀ m:Five,X m*(X j*del m i)=X j*(X m*del m i) by intro;ring]
   rw [←Finset.sum_mul,←Finset.mul_sum,q,pick]
 change (∑ m:Five,X m*(det2 m j i*Q p a-2*X i*y0 X m j-2*p 0*mix X m j i))=_
 simp only [mul_sub,Finset.sum_sub_distrib]
 simp_rw [show ∀ m:Five,X m*(det2 m j i*Q p a)=X m*det2 m j i*Q p a by intro;ring,
   show ∀ m:Five,X m*(2*X i*y0 X m j)=2*X i*(X m*y0 X m j) by intro;ring,
   show ∀ m:Five,X m*(2*p 0*mix X m j i)=2*p 0*(X m*mix X m j i) by intro;ring]
 rw [←Finset.sum_mul,d,←Finset.mul_sum,e,←Finset.mul_sum,f];unfold X;simp only [Pi.sub_apply];ring
private lemma numerator_zero {p a:V}(ha:a 0=0){i:Five}(hi:i≠0)(j:Five):
 numerF p a 0 j i-2*p 0*((p i-a i)*del j 0-p 0*del j i)=num p a j i:=by
 unfold numerF num det2 mix y0
 simp only [Pi.sub_apply,ha,sub_zero,del_self]
 rw [show del 0 i=0 by simp [del,hi.symm]]
 ring
lemma scaled_contraction(n:ℕ){p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ){i:Five}(hi:i≠0)(j:Five):
 (∑ m:Five,logarithmic n p a m*fluxDensity C a i p m j)=
 2*(n:ℝ)*MaxwellSource.source C a i p j/(p 0)^3:=by
 have D:0<Q p a:=qpos hz ha
 have e (m:Five):logarithmic n p a m*fluxDensity C a i p m j=
   (2*C*(n:ℝ)/((p 0)*(Q p a)^4))*(del m 0*numerF p a m j i)-
   (4*C*(n:ℝ)/(Q p a)^5)*((p m-a m)*numerF p a m j i):=by
   unfold logarithmic fluxDensity;field_simp [D.ne',hz.ne'] <;>ring
 simp_rw [e,Finset.sum_sub_distrib,←Finset.mul_sum]
 have H:(∑ m:Five,del m 0*numerF p a m j i)=numerF p a 0 j i:=by simp [del]
 rw [H,contraction ha]
 unfold MaxwellSource.source
 have Z:=numerator_zero (p:=p) ha hi j
 rw [←Z]
 field_simp [D.ne',hz.ne'] <;>ring
lemma maxwell_read {p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ)(i j:Five):
 (∑ m:Five,dir (fun x=>fluxDensity C a i x m j) p m)=0:=by
 have H:=MaxwellSource.homogeneous hz ha C i j
 unfold MaxwellSource.maxwell at H
 have e (m:Five):dir (fun w=>MaxwellSource.curl C a i w m j/w 0) p m=dir (fun w=>fluxDensity C a i w m j) p m:=by
   have v:∀ᶠ t in 𝓝 (0:ℝ),0<seg p m t 0:=(pD p m 0).continuousAt.eventually (by simpa using lt_mem_nhds hz)
   have h:(fun t=>MaxwellSource.curl C a i (seg p m t) m j/seg p m t 0)=ᶠ[𝓝 0] fun t=>fluxDensity C a i (seg p m t) m j:=v.mono fun t ht=>MaxwellSource.measured_curl ht ha C i m j
   exact h.deriv_eq
 simpa only [e] using H
theorem homogeneous(n:ℕ){p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ){i:Five}(hi:i≠0)(j:Five):
 (∑ m:Five,dir (fun x=>curl n C a i x m j/x 0) p m)=(n:ℝ)*((n:ℝ)+2)*source n C a i p j/(p 0)^3:=by
 have e (m:Five):dir (fun x=>curl n C a i x m j/x 0) p m=
  ((n:ℝ)+2)/2*scale n p a*(logarithmic n p a m*fluxDensity C a i p m j+
   dir (fun x=>fluxDensity C a i x m j) p m):=by
   have v:∀ᶠ t in 𝓝 (0:ℝ),0<seg p m t 0:=(pD p m 0).continuousAt.eventually (by simpa using lt_mem_nhds hz)
   have h:(fun t=>curl n C a i (seg p m t) m j/seg p m t 0)=ᶠ[𝓝 0] fun t=>flux n C a i (seg p m t) m j:=v.mono fun t ht=>measured_curl n ht ha C i m j
   unfold dir
   rw [h.deriv_eq]
   have D:=(((scaleD n hz ha m).const_mul (((n:ℝ)+2)/2)).mul (flux_diff hz ha C i m j).hasDerivAt).deriv
   unfold flux
   have E:(fun t=>((n:ℝ)+2)/2*scale n (seg p m t) a*fluxDensity C a i (seg p m t) m j)=(fun t=>((n:ℝ)+2)/2*scale n (seg p m t) a)*(fun t=>fluxDensity C a i (seg p m t) m j):=by funext t;rfl
   rw [E,D];simp only [seg0];ring
 simp_rw [e,←Finset.mul_sum,Finset.sum_add_distrib,scaled_contraction n hz ha C hi j,maxwell_read hz ha C i j]
 unfold source;ring
end AdS5CFT4.Protected.Witten.ProcaSource
#print axioms AdS5CFT4.Protected.Witten.ProcaSource.homogeneous
