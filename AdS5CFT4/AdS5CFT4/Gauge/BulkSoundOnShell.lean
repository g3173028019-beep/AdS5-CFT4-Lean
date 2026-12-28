import AdS5CFT4.Gauge.BulkSoundResolvent

/-! # Recovering the original sound equation from the solved radial moments

The moment zero is used before differentiating, giving a C¹ field up to
each endpoint, a C² field on the open exterior, and a nonconstant-coefficient
gravitational equation there. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter MeasureTheory
open ShearVolterra (Seg clip)
open scoped Topology

def normalY (c q : ℂ) (t : ℝ) := 1-∫v in t..1, extn (solveD c q) v
def flux (c q : ℂ) (t : ℝ) := -(∫v in 0..t,(v:ℂ)^2*extn (drive c q) v)

theorem y_der (c q : ℂ) (t : ℝ) : HasDerivAt (normalY c q) (extn (solveD c q) t) t := by
  have a:=ext_cont (solveD c q)
  have d:=intervalIntegral.integral_hasDerivAt_left (a:=t) (b:=1) (a.intervalIntegrable t 1)
    (a.stronglyMeasurableAtFilter ..) a.continuousAt
  apply ((hasDerivAt_const t (1:ℂ)).fun_sub d).congr_deriv;simp
theorem flux_der (c q : ℂ) (t : ℝ) : HasDerivAt (flux c q) (-((t:ℂ)^2*extn (drive c q) t)) t := by
  have a := (Complex.continuous_ofReal.pow 2).mul (ext_cont (drive c q))
  exact (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=t) (a.intervalIntegrable 0 t)
    (a.stronglyMeasurableAtFilter ..) a.continuousAt).neg
theorem y_eq (c q : ℂ) (u : Seg) : normalY c q u=profile c q u := by
  change 1-(∫v in (u:ℝ)..1, extn (solveD c q) v)=1+primitive (solveD c q) u
  rw [primitive_exact];rfl

theorem g_nz {c : ℂ} (ok : IsUnit (den c)) (u : Seg) : g c u≠0 := by
  have e:=congrArg (fun W : S=>W u) (Ring.inverse_mul_cancel _ ok)
  change invDen c u*den c u=1 at e;rw [den_val] at e
  intro z;rw [z,mul_zero] at e;exact zero_ne_one e
theorem flux_law {c q : ℂ} (ok : good c q) (ev : evans c q=0) (u : Seg) :
    coefA c u*(solveD c q u)=flux c q u := by
  have e:=congrArg (fun W : S=>W u) (radial_fixed ok)
  change solveD c q u= -(den c u^2*green (drive c q) u) at e
  have k:=green_exact (drive c q) u
  change moment (drive c q)=0 at ev
  rw [ev,mul_zero,sub_zero] at k
  rw [e,den_val];unfold flux coefA;rw [←k];field_simp [g_nz ok.1 u]

theorem drive_law {c q : ℂ} (ok : IsUnit (den c)) (u : Seg) :
    ((u:ℝ):ℂ)^2*drive c q u=coefB c q u*(solveD c q u)+coefV c q u*(profile c q u) := by
  have v : rMap c u=r c u := by change _*1+_*(((u:ℝ):ℂ)^4-6)+_*((u:ℝ):ℂ)^3+_*((u:ℝ):ℂ)^2+_*((u:ℝ):ℂ)+3=_;unfold r;ring
  change ((u:ℝ):ℂ)^2*((2*I*c*q*(((u:ℝ):ℂ)^2*(invDen c u)^2))*(solveD c q u)+
    (lead c q*(((u:ℝ):ℂ)*(invDen c u)^3)+q^2*(rMap c u*(1+(u:ℝ):ℂ)⁻¹*(invDen c u)^3))*(profile c q u))=_
  rw [v,iv_val ok];unfold coefB coefV lead;ring

theorem ad {c : ℂ} {t : ℝ} (hg : g c t≠0) : HasDerivAt (fun x : ℝ=>coefA c x) (coefAd c t) t := by
  have v : HasDerivAt (fun x : ℝ=>(x:ℂ)) (1:ℂ) t := (hasDerivAt_id' t).ofReal_comp
  have e : HasDerivAt (fun x : ℝ=>g c x) (2*(t:ℂ)) t := by
    apply (((v.pow 2).const_add (3*c^2)).sub_const 3).congr_deriv;ring
  have ff : HasDerivAt (fun x : ℝ=>f x) (-2*(t:ℂ)) t := by
    apply ((hasDerivAt_const t (1:ℂ)).fun_sub (v.pow 2)).congr_deriv;ring
  have w:=((v.pow 3).mul ff).div (e.pow 2) (pow_ne_zero _ hg)
  apply w.congr_deriv
  change ((3*(t:ℂ)^(3-1)*1*f t+(t:ℂ)^3*(-2*t))*(g c t)^2-(t:ℂ)^3*f t*(2*g c t^(2-1)*(2*t)))/((g c t)^2)^2=coefAd c t
  unfold coefAd;field_simp [hg];ring

theorem on_shell {c q : ℂ} (ok : good c q) (ev : evans c q=0) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    ∃d2:ℂ,HasDerivAt (extn (solveD c q)) d2 t ∧
      regular c q t ((t:ℂ)^2*normalY c q t)
        (2*t*normalY c q t+(t:ℂ)^2*extn (solveD c q) t)
        (2*normalY c q t+4*t*extn (solveD c q) t+(t:ℂ)^2*d2)=0 := by
  let u : Seg:=⟨t,ht.1.le,ht.2.le⟩
  have hg : g c t≠0:=g_nz ok.1 u
  have hp : (1+(t:ℂ))≠0 := by exact_mod_cast (show 1+t≠0 by linarith [ht.1])
  have ha : coefA c t≠0 := by
    unfold coefA;apply div_ne_zero;apply mul_ne_zero;exact pow_ne_zero _ (ofReal_ne_zero.mpr ht.1.ne')
    · unfold f;exact_mod_cast (show 1-t^2≠0 by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [ht.1])])
    · exact pow_ne_zero _ hg
  have eq : (fun s : ℝ=>coefA c s*extn (solveD c q) s)=ᶠ[𝓝 t]flux c q := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    let x : Seg:=⟨s,hs.1.le,hs.2.le⟩
    simpa only [←ext_val (solveD c q) x] using flux_law ok ev x
  have ed : extn (solveD c q)=ᶠ[𝓝 t] fun v=>flux c q v/coefA c v := by
    filter_upwards [eq,(ad hg).continuousAt.eventually_ne ha] with s e ne;exact (eq_div_iff ne).mpr (by rw [mul_comm];exact e)
  have v:=((flux_der c q t).div (ad hg) ha).congr_of_eventuallyEq ed
  refine ⟨_,v,?_⟩
  have D:=((ad hg).mul v).congr_of_eventuallyEq eq.symm |>.unique (flux_der c q t)
  rw [in_divergence hg hp]
  have de:=drive_law (q:=q) ok.1 u
  rw [←ext_val (drive c q) u,←ext_val (solveD c q) u,←y_eq] at de
  change (t:ℂ)^2*extn (drive c q) t=_ at de
  rw [de] at D ⊢
  apply mul_eq_zero_of_right;linear_combination D

#print axioms on_shell
end AdS5CFT4.Gauge.BulkSound
