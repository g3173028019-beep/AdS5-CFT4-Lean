import AdS5CFT4.Moduli.D3TwoCenterNullCircle
/-! Physical radii and local stability diagnostics of the actual
symmetric-circle class. The inner branch is not a full local
minimum: its axial Hessian has the opposite sign. No statement
about all non-circular trapped geodesics follows. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real

def radius(a x:ℝ):ℝ:=a*sqrt x

theorem physical_q {a x:ℝ}(ap:0<a)(xp:0<x):q a (radius a x)=x:=by
  unfold q radius
  rw [mul_pow,sq_sqrt xp.le]
  field_simp [ap.ne']

theorem q_pos {a s:ℝ}(ap:0<a)(sp:0<s):0<q a s:=by unfold q;positivity
theorem μ_pos {a C:ℝ}(ap:0<a)(cp:0<C):0<μ a C:=by unfold μ;positivity

theorem below_threshold_no_circle {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)(h:μ a C<27):
    Fd (μ a C) (q a s)≠0:=by
  intro e
  obtain ⟨A,E⟩:=(actual_critical_iff (μ_pos ap cp) (q_pos ap sp)).mp e
  have M:27≤criticalCharge (q a s):=(minimum_critical_charge A).1
  linarith

theorem critical_threshold_radius {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)(h:μ a C=27):
    Fd (μ a C) (q a s)=0↔q a s=2:=by
  constructor
  · intro e
    obtain ⟨A,E⟩:=(actual_critical_iff (μ_pos ap cp) (q_pos ap sp)).mp e
    exact (minimum_critical_charge A).2.mp (E.symm.trans h)
  · intro e;rw [h,e];norm_num [Fd]

theorem both_actual_physical_radii {a C:ℝ}(ap:0<a)(cp:0<C)(h:27<μ a C):
    ∃si so:ℝ,0<si ∧ si<so ∧ 1<q a si ∧ q a si<2 ∧ 2<q a so ∧
      Fd (μ a C) (q a si)=0 ∧ Fd (μ a C) (q a so)=0 ∧
      (∀s>0,Fd (μ a C) (q a s)=0↔s=si∨s=so) ∧
      (0<deriv (fun r=>deriv (fun r=>potential a C 0 r) r) si) ∧
      (deriv (fun z=>deriv (fun z=>potential a C z si) z) 0<0) ∧
      (deriv (fun r=>deriv (fun r=>potential a C 0 r) r) so<0):=by
  obtain ⟨x,y,X,Y,hx,hy,roots⟩:=both_critical_branches h
  let si:=radius a x
  let so:=radius a y
  have xp:0<x:=by linarith [X.1]
  have yp:0<y:=by linarith
  have ip:0<si:=by unfold si radius;positivity
  have op:0<so:=by unfold so radius;positivity
  have iq:q a si=x:=physical_q ap xp
  have oq:q a so=y:=physical_q ap yp
  have io:si<so:=by
    unfold si so radius
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt xp.le (by linarith [X.2])) ap
  have ici:Fd (μ a C) (q a si)=0:=by rw [iq];exact hx
  have oci:Fd (μ a C) (q a so)=0:=by rw [oq];exact hy
  have AX:si^2<5*a^2:=by
    have Q:si^2/a^2=x:=iq
    field_simp [ap.ne'] at Q
    nlinarith [mul_pos (sq_pos_of_pos ap) (show 0<5-x by linarith [X.2])]
  refine ⟨si,so,ip,io,iq.symm ▸ X.1,iq.symm ▸ X.2,oq.symm ▸ Y,ici,oci,?_,
    radial_hessian_inner ap cp ip ici (iq.symm ▸ X.2),axial_instability_hessian a cp ip AX,
    radial_hessian_outer ap cp op oci (oq.symm ▸ Y)⟩
  intro r rp
  rw [roots (q a r) (q_pos ap rp),←iq,←oq]
  have eq(t:ℝ)(tp:0<t):q a r=q a t↔r=t:=by
    unfold q
    rw [div_left_inj' (pow_ne_zero _ ap.ne'),sq_eq_sq₀ rp.le tp.le]
  rw [eq si ip,eq so op]

theorem threshold_degenerate_radial {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (h:μ a C=27)(crit:Fd (μ a C) (q a s)=0):
    deriv (fun r=>deriv (fun r=>potential a C 0 r) r) s=0:=by
  have eq: q a s=2:=(critical_threshold_radius ap cp sp h).mp crit
  rw [actual_radial_hessian ap cp sp crit,Fdd,eq]
  ring

#print axioms below_threshold_no_circle
#print axioms critical_threshold_radius
#print axioms both_actual_physical_radii
#print axioms threshold_degenerate_radial
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
