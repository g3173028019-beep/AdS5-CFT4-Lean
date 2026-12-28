import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.D3RadialPenrose
open Real Filter Set
open scoped Topology BigOperators

def D(Q r:ℝ):ℝ:=r^4+Q
def b(Q r:ℝ):ℝ:=D Q r ^ (1/4:ℝ)
def a(Q r:ℝ):ℝ:=r/b Q r
def H(Q r:ℝ):ℝ:=1+Q/r^4
def f(Q r:ℝ):ℝ:= (sqrt (H Q r))⁻¹
lemma Dp {Q:ℝ}(hq:0<Q)(r:ℝ):0<D Q r:=by unfold D; positivity
lemma bp {Q:ℝ}(hq:0<Q)(r:ℝ):0<b Q r:=Real.rpow_pos_of_pos (Dp hq r) _
theorem b_four {Q:ℝ}(hq:0<Q)(r:ℝ):b Q r^4=D Q r:=by
  unfold b
  rw [←Real.rpow_mul_natCast (Dp hq r).le (1/4:ℝ) 4]
  norm_num
lemma Djet(Q r:ℝ):HasDerivAt (D Q) (4*r^3) r:=by
  change HasDerivAt (fun x:ℝ=>x^4+Q) (4*r^3) r
  convert (hasDerivAt_pow 4 r).add_const Q using 1 <;> ring
theorem actual_metric_scales {Q r:ℝ}(hq:0<Q)(hr:0<r):
    f Q r=a Q r^2 ∧ r^2/f Q r=b Q r^2 := by
  have hb:=bp hq r
  have hw : H Q r=(b Q r^2/r^2)^2 := by
    calc
      _ = D Q r/r^4 := by unfold H D; field_simp [hr.ne'] <;>ring
      _ = _ := by rw [←b_four hq r];ring
  have hs:sqrt (H Q r)=b Q r^2/r^2:=by rw [hw,Real.sqrt_sq (by positivity)]
  unfold f a
  rw [hs]
  constructor <;> field_simp [hb.ne',hr.ne'] <;> ring

-- Dr=E du, dt=dr/f−ε²dv/E, originally ds²=-f dt²+dr²/f+f |dx|²+(r²/f)·dΩ².
def parallelNorm (x:Fin 3→ℝ):ℝ:=∑ i,x i^2
def sphereNorm (y:Fin 5→ℝ):ℝ:=∑ i,y i^2
def sphereDot (x y:Fin 5→ℝ):ℝ:=∑ i,x i*y i
def originalScaled (F r E eps du dv:ℝ)(dx:Fin 3→ℝ)(y dy:Fin 5→ℝ):ℝ:=
  (-F*(E*du/F-eps^2*dv/E)^2+(E*du)^2/F+F*eps^2*parallelNorm dx+
     r^2/F*(eps^2*sphereNorm dy+eps^4*(sphereDot y dy)^2/(1-eps^2*sphereNorm y)))/eps^2
def regularPull (F r E eps du dv:ℝ)(dx:Fin 3→ℝ)(y dy:Fin 5→ℝ):ℝ:=
  2*du*dv-eps^2*F*dv^2/E^2+F*parallelNorm dx+
    r^2/F*(sphereNorm dy+eps^2*(sphereDot y dy)^2/(1-eps^2*sphereNorm y))
theorem actual_scaled_pull {F r E eps du dv:ℝ}(hf:F≠0)(hE:E≠0)(he:eps≠0)
    (dx:Fin 3→ℝ)(y dy:Fin 5→ℝ)(hs:1-eps^2*sphereNorm y≠0):
    originalScaled F r E eps du dv dx y dy=regularPull F r E eps du dv dx y dy:=by
  unfold originalScaled regularPull
  field_simp [hf,hE,he,hs] <;> ring
theorem actual_rosen_limit {Q r E du dv:ℝ}(hq:0<Q)(hr:0<r)(hE:E≠0)
    (dx:Fin 3→ℝ)(y dy:Fin 5→ℝ):
    Tendsto (fun eps:ℝ=>regularPull (f Q r) r E eps du dv dx y dy) (𝓝 0)
      (𝓝 (2*du*dv+a Q r^2*parallelNorm dx+b Q r^2*sphereNorm dy)):=by
  have hs:=actual_metric_scales hq hr
  have hc:ContinuousAt (fun eps:ℝ=>regularPull (f Q r) r E eps du dv dx y dy) 0:=by
    unfold regularPull
    fun_prop (disch := simp)
  convert hc.tendsto using 1
  simp only [regularPull,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,zero_div,sub_zero,add_zero]
  rw [hs.2,hs.1]
-- The two original RR volume forms both lose a factor ε in the fiveform Penrose scaling.
theorem actual_flux_weight {E eps:ℝ}(he:eps≠0)(hE:E≠0):
    ((eps^2/E)*E*eps^3)/eps^4=eps ∧ eps^5/eps^4=eps:=by
  constructor <;> field_simp [he,hE] <;> ring

def b1(Q r:ℝ):ℝ:=b Q r*r^3/D Q r
def a1(Q r:ℝ):ℝ:=Q/(D Q r*b Q r)
def P(Q r:ℝ):ℝ:=Q*r^2/(D Q r)^2
theorem actual_b_jet {Q r:ℝ}(hq:0<Q):HasDerivAt (b Q) (b1 Q r) r:=by
  have hp:=Dp hq r
  have j:HasDerivAt (fun t:ℝ=>t^(1/4:ℝ)) ((1/4:ℝ)*D Q r^((1/4:ℝ)-1)) (D Q r):=
    Real.hasDerivAt_rpow_const (Or.inl hp.ne')
  apply (j.comp r (Djet Q r)).congr_deriv
  unfold b1 b
  rw [Real.rpow_sub hp,Real.rpow_one]
  ring
theorem actual_a_jet {Q r:ℝ}(hq:0<Q):HasDerivAt (a Q) (a1 Q r) r:=by
  have hb:=bp hq r
  have hd:=Dp hq r
  apply ((hasDerivAt_id r).div (actual_b_jet hq) hb.ne').congr_deriv
  unfold a1 b1
  field_simp [hb.ne',hd.ne']
  unfold D; simp only [id_eq];ring
theorem actual_b_second {Q r:ℝ}(hq:0<Q):HasDerivAt (b1 Q) (3*P Q r*b Q r) r:=by
  have hd:=Dp hq r
  have hb:=bp hq r
  apply (((actual_b_jet hq).mul (hasDerivAt_pow 3 r)).div (Djet Q r) hd.ne').congr_deriv
  unfold b1 P
  simp only [Pi.mul_apply]
  field_simp [hd.ne'];unfold D;ring
theorem actual_a_second {Q r:ℝ}(hq:0<Q):HasDerivAt (a1 Q) (-5*P Q r*a Q r) r:=by
  have hd:=Dp hq r
  have hb:=bp hq r
  apply ((hasDerivAt_const r Q).div ((Djet Q r).mul (actual_b_jet hq)) (mul_ne_zero hd.ne' hb.ne')).congr_deriv
  unfold P a b1
  simp only [Pi.mul_apply]
  field_simp [hd.ne',hb.ne'];ring
-- Rosen to Brinkmann actual one-screen-coordinate differential, with A=E d_r scale and B=E² d_r² scale.
theorem actual_brinkmann_block {g A C X du dV dX:ℝ}(hg:g≠0):
    2*du*(dV+(A/g)*X*dX+(C/g-(A/g)^2)*X^2*du/2)+
      g^2*((dX-(A/g)*X*du)/g)^2
      =2*du*dV+dX^2+(C/g)*X^2*du^2:=by field_simp [hg];ring

def along(Q E r0 u:ℝ):ℝ:=-5*E^2*P Q (r0+E*u)
def angular(Q E r0 u:ℝ):ℝ:=3*E^2*P Q (r0+E*u)
theorem actual_affine_jets {Q E r0 u:ℝ}(hq:0<Q):
    HasDerivAt (fun s=>a Q (r0+E*s)) (E*a1 Q (r0+E*u)) u ∧
    HasDerivAt (fun s=>E*a1 Q (r0+E*s)) (along Q E r0 u*a Q (r0+E*u)) u ∧
    HasDerivAt (fun s=>b Q (r0+E*s)) (E*b1 Q (r0+E*u)) u ∧
    HasDerivAt (fun s=>E*b1 Q (r0+E*s)) (angular Q E r0 u*b Q (r0+E*u)) u:=by
  have jr:HasDerivAt (fun s:ℝ=>r0+E*s) E u:=by
    convert (hasDerivAt_const u r0).add ((hasDerivAt_id u).const_mul E) using 1 <;> first | rfl | (funext s;rfl) | ring
  refine ⟨?_,?_,?_,?_⟩
  · convert (actual_a_jet (r:=r0+E*u) hq).comp u jr using 1 <;> first | rfl | ring
  · convert ((actual_a_second (r:=r0+E*u) hq).comp u jr).const_mul E using 1 <;> simp [along] <;> ring
  · convert (actual_b_jet (r:=r0+E*u) hq).comp u jr using 1 <;> first | rfl | ring
  · convert ((actual_b_second (r:=r0+E*u) hq).comp u jr).const_mul E using 1 <;> simp [angular] <;> ring
theorem actual_vacuum_trace(Q E r0 u:ℝ):3*along Q E r0 u+5*angular Q E r0 u=0:=by unfold along angular;ring
theorem actual_throat_limit {Q:ℝ}(hq:0<Q):Tendsto (P Q) (𝓝 0) (𝓝 0):=by
  have hc:ContinuousAt (P Q) 0:=by unfold P D;fun_prop (disch := simp [hq.ne'])
  simpa [P,D] using hc.tendsto
theorem actual_flat_limit {Q:ℝ}(hq:0<Q):Tendsto (P Q) atTop (𝓝 0):=by
  have hz:Tendsto (fun r:ℝ=>Q/r^6) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (6:ℕ)≠0))
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall (fun r=>by unfold P;positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hd:=Dp hq r
    unfold P
    apply (div_le_div_iff₀ (sq_pos_of_pos hd) (pow_pos hr 6)).2
    have hd2 : 0≤Q^2+2*Q*r^4:=by positivity
    calc
      Q*r^2*r^6=Q*r^8:=by ring
      _ ≤ Q*(D Q r)^2:=by unfold D;nlinarith [mul_nonneg hq.le hd2]
theorem actual_peak {Q r u:ℝ}(hq:0<Q)(hr:0<r)(hu:0<u)(he:Q=3*u^4):
    P Q r≤P Q u ∧ (P Q r=P Q u↔r=u):=by
  have hd:=Dp hq r
  have heD:=Dp hq u
  have fac: Q*u^2*(D Q r)^2-Q*r^2*(D Q u)^2 =
      Q*u^2*(r^2-u^2)^2*(r^4+2*r^2*u^2+9*u^4):=by rw [he];unfold D;ring
  have pos:0<Q*u^2*(r^4+2*r^2*u^2+9*u^4):=by positivity
  constructor
  · unfold P
    apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos heD)).2
    nlinarith [mul_nonneg pos.le (sq_nonneg (r^2-u^2))]
  · constructor
    · intro e
      unfold P at e
      have eq:Q*r^2*(D Q u)^2=Q*u^2*(D Q r)^2:=(div_eq_div_iff (pow_ne_zero 2 hd.ne') (pow_ne_zero 2 heD.ne')).mp e
      rw [eq,sub_self] at fac
      have Z : (Q*u^2*(r^4+2*r^2*u^2+9*u^4))*(r^2-u^2)^2=0 := by linear_combination -fac
      have hz:(r^2-u^2)^2=0:=(mul_eq_zero.mp Z).resolve_left pos.ne'
      have hz1 : r^2-u^2=0 := by
        by_contra hn;exact (pow_ne_zero 2 hn) hz
      have hz2:(r-u)*(r+u)=0:=by linear_combination hz1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right (by positivity))
    · rintro rfl;rfl
theorem actual_mode_band {Q E C n u:ℝ}(hq:0<Q)(hu:0<u)(he:Q=3*u^4):
    (∃ r:ℝ,0<r ∧ n^2-C^2*3*E^2*P Q r<0) ↔ n^2<C^2*9*E^2/(16*u^2):=by
  have hpeak: 3*E^2*P Q u=9*E^2/(16*u^2):=by unfold P D;rw [he];field_simp [hu.ne'];ring
  have hs : C^2*3*E^2*P Q u=C^2*9*E^2/(16*u^2) := calc
    _=C^2*(3*E^2*P Q u):=by ring
    _=C^2*(9*E^2/(16*u^2)):=congrArg (fun x=>C^2*x) hpeak
    _=_:=by ring
  constructor
  · rintro ⟨r,hr,hn⟩
    have hl:=mul_le_mul_of_nonneg_left (actual_peak hq hr hu he).1 (show 0≤C^2*3*E^2 by positivity)
    calc n^2 < C^2*3*E^2*P Q r := by linarith
         _ ≤ C^2*3*E^2*P Q u := by simpa [mul_assoc] using hl
         _ = _ := hs
  · intro hn;refine ⟨u,hu,?_⟩
    linarith
#print axioms actual_rosen_limit
#print axioms actual_affine_jets
#print axioms actual_brinkmann_block
#print axioms actual_mode_band
end AdS5CFT4.Moduli.D3RadialPenrose
