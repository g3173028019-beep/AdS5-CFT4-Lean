import AdS5CFT4.Moduli.D3JostReadout
import AdS5CFT4.Moduli.D3ConservedWaves

/-! Absolute scattering normalization: two unit-outgoing solutions
have vanishing mutual W, while the conjugate incoming wave has
Wronskian 2i with either. These identities are propagated down from
infinity, without taking a nonexistent limit of e^(2ix). -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter
open scoped Topology
def hat (F:ℝ→ℂ)(x:ℝ):ℂ:=F x/(osc x*((x^Jost.p:ℝ):ℂ))
theorem scaling_sq {x:ℝ}(hx:0<x) : ((x^Jost.p:ℝ):ℂ)^2=(x:ℂ)^3 :=by
  have r:(x^Jost.p)^2=x^3:=by
    rw [sq,←Real.rpow_add hx,show Jost.p+Jost.p=(3:ℝ) by norm_num[Jost.p]];norm_num
  exact_mod_cast r
theorem paired(c d k g v h w:ℂ)(u:c≠0)(f:d≠0)(j:k≠0):
    (c*d)*(g/(c*k)*(w/(d*k))-v/(c*k)*(h/(d*k)))=(g*w-v*h)/k^2:=by field_simp <;> ring
theorem out_in {a:ℝ}(D E:Near.Data a){x:ℝ}(hx:0<x):
    Near.scaledW D E x=(osc x)^2*(hat D.g x*hat E.v x-hat D.v x*hat E.g x) ∧
    Near.scaledW (Near.cc D) E x= star (hat D.g x)*hat E.v x-star (hat D.v x)*hat E.g x:=by
  let k:ℂ:=((x^Jost.p:ℝ):ℂ)
  have nz:k≠0:=by dsimp only [k]; exact_mod_cast (Real.rpow_pos_of_pos hx Jost.p).ne'
  have n:osc x≠0:=Complex.exp_ne_zero _
  have unit:star (osc x)*osc x=1:=by
    change (starRingEnd ℂ) (osc x)*osc x=1
    rw [mul_comm,Complex.mul_conj',osc_norm];norm_num
  constructor
  · rw [Near.scaledW,←scaling_sq hx,pow_two (osc x)]
    exact (paired (osc x) (osc x) k _ _ _ _ n n nz).symm
  · have alg:=paired (star (osc x)) (osc x) k (star (D.g x)) (star (D.v x)) (E.g x) (E.v x)
        (by simpa using n) n nz
    rw [unit,one_mul] at alg
    rw [Near.scaledW,←scaling_sq hx]
    change (star (D.g x)*E.v x-star (D.v x)*E.g x)/k^2=_
    unfold hat;simpa [k,map_div₀,map_mul,Complex.star_def] using alg.symm

theorem fluxes {a:ℝ}(D E:Near.Data a)(hd:outgoing D)(he:outgoing E){x:ℝ}(hx:0<x):
    Near.scaledW D E x=0 ∧ Near.scaledW (Near.cc D) E x=2*I :=by
  change Tendsto (hat D.g) atTop (𝓝 1) ∧ Tendsto (hat D.v) atTop (𝓝 I) at hd
  change Tendsto (hat E.g) atTop (𝓝 1) ∧ Tendsto (hat E.v) atTop (𝓝 I) at he
  have h0:=((hd.1.mul he.2).sub (hd.2.mul he.1))
  simp only [one_mul,mul_one,sub_self] at h0
  have w:=osc_suppresses (F:=fun t↦(osc t)^2) (by intro t;rw [norm_pow,osc_norm,one_pow]) h0
  have herm:=(hd.1.star.mul he.2).sub (hd.2.star.mul he.1)
  have val:star (1:ℂ)*I-star I*1=2*I:=by simp [Complex.star_def];ring
  rw [val] at herm
  constructor
  · exact Near.eval_infty D E (w.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (out_in D E ht).1.symm)) hx
  · exact Near.eval_infty (Near.cc D) E (herm.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (out_in D E ht).2.symm)) hx

theorem same_outgoing {a:ℝ}(D E:Near.Data a)(hd:outgoing D)(he:outgoing E){x:ℝ}(hx:0<x):
    D.g x=E.g x ∧ D.v x=E.v x :=by
  obtain ⟨raw,_⟩:=fluxes D E hd he hx
  have cross:=(fluxes E D he hd hx).2
  have own:=(fluxes E E he he hx).2
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have nz:star (E.g x)*E.v x-star (E.v x)*E.g x≠0:=by
    change (star (E.g x)*E.v x-star (E.v x)*E.g x)/(x:ℂ)^3=2*I at own
    intro h;rw [h,zero_div] at own;exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) own.symm
  simp only [Near.scaledW,Near.cc] at raw cross own
  field_simp at raw cross own
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination (norm:=ring_nf) (star (E.g x))*raw-(E.g x)*(own-cross)
  · apply mul_left_cancel₀ nz
    linear_combination (norm:=ring_nf) (star (E.v x))*raw-(E.v x)*(own-cross)

#print axioms same_outgoing
end AdS5CFT4.Moduli.Absorb.Outer
