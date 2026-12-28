import AdS5CFT4.Perturbative.OctagonTriangleRay
/-! The actual involutive Feynman parameter change that converts
the ray-integrated logarithm of the off-shell scalar triangle to
twice the one-loop UD logarithm. The measure is preserved with
the actual absolute Jacobian. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open scoped Topology

def triDen(t u:ℝ):ℝ:=t*u^2+(1-2*t)*u+t
def moebDen(t u:ℝ):ℝ:=t+(1-t)*u
def moeb(t u:ℝ):ℝ:=t*(1-u)/moebDen t u

theorem triDen_pos(t u:ℝ)(T:0<t)(U:0<u):0<triDen t u:=by
  unfold triDen
  rw [show t*u^2+(1-2*t)*u+t=u+t*(1-u)^2 by ring]
  positivity

theorem moebDen_pos(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):0 < moebDen t u:=by
  unfold moebDen
  rw [show t+(1-t)*u=t*(1-u)+u by ring]
  exact add_pos (mul_pos T (sub_pos.mpr U.2)) U.1

theorem moeb_mem(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):moeb t u∈Ioo 0 1:=by
  have A:=moebDen_pos t u T U
  unfold moeb
  constructor
  · exact div_pos (mul_pos T (sub_pos.mpr U.2)) A
  · apply (div_lt_iff₀ A).mpr
    unfold moebDen
    nlinarith [U.1]

theorem moeb_involution(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):moeb t (moeb t u)=u:=by
  have A:=moebDen_pos t u T U
  have E:moebDen t (moeb t u)=t/moebDen t u:=by
    change t+(1-t)*(t*(1-u)/moebDen t u)=t/moebDen t u
    field_simp [A.ne']
    unfold moebDen
    ring
  have F:1-moeb t u=u/moebDen t u:=by
    unfold moeb
    field_simp [A.ne']
    unfold moebDen
    ring
  change t*(1-moeb t u)/moebDen t (moeb t u)=u
  rw [E,F,show t*(u/moebDen t u)=t*u/moebDen t u by ring,
    div_div_div_cancel_right₀ A.ne']
  field_simp [T.ne']

theorem moeb_image(t:ℝ)(T:0<t):moeb t '' Ioo 0 1=Ioo 0 1:=by
  ext u;constructor
  · rintro ⟨x,X,rfl⟩; exact moeb_mem t x T X
  · intro U
    exact ⟨moeb t u,moeb_mem t u T U,moeb_involution t u T U⟩

theorem moeb_inj(t:ℝ)(T:0<t):InjOn (moeb t) (Ioo 0 1):=by
  intro x X y Y E
  rw [←moeb_involution t x T X,←moeb_involution t y T Y,E]

theorem moeb_jet(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):
    HasDerivAt (moeb t) (-t/(moebDen t u)^2) u:=by
  have A:=moebDen_pos t u T U
  have B:=(((hasDerivAt_id u).const_sub 1).const_mul t).div
    (((hasDerivAt_id u).const_mul (1-t)).const_add t) A.ne'
  convert B using 1
  · rfl
  · unfold moebDen
    simp only [id_eq]
    ring

theorem moeb_den(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):
    triDen t (moeb t u)=t*triDen t u/(moebDen t u)^2:=by
  have A:=moebDen_pos t u T U
  apply (eq_div_iff (pow_ne_zero 2 A.ne')).mpr
  unfold triDen moeb
  field_simp [A.ne']
  unfold moebDen
  ring

theorem moebJac(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):
    abs (-t/(moebDen t u)^2) • duDensity 1 t (moeb t u)= -log (moeb t u)/triDen t u:=by
  unfold duDensity
  change abs (-t/(moebDen t u)^2) * ((-log (moeb t u))^1/triDen t (moeb t u))=_
  have A:=moebDen_pos t u T U
  rw [abs_div,abs_neg,abs_of_pos T,abs_of_pos (sq_pos_of_pos A),pow_one,moeb_den t u T U]
  field_simp [A.ne',T.ne',(triDen_pos t u T U.1).ne']

theorem moeb_log_integral(t:ℝ)(T:0<t):
    (∫u in Ioo 0 1,-log (moeb t u)/triDen t u)=duIntegral 1 t:=by
  have A:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=moeb t) measurableSet_Ioo
    (fun u U=>(moeb_jet t u T U).hasDerivWithinAt) (moeb_inj t T) (duDensity 1 t)
  rw [moeb_image t T] at A
  unfold duIntegral
  rw [A]
  exact setIntegral_congr_fun measurableSet_Ioo fun u U=>(moebJac t u T U).symm

theorem moeb_log_L1(t:ℝ)(T:0<t)(J:IntegrableOn (duDensity 1 t) (Ioo 0 1)):
    IntegrableOn (fun u=> -log (moeb t u)/triDen t u) (Ioo 0 1):=by
  have A:=integrableOn_image_iff_integrableOn_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=moeb t) measurableSet_Ioo
    (fun u U=>(moeb_jet t u T U).hasDerivWithinAt) (moeb_inj t T) (duDensity 1 t)
  rw [moeb_image t T] at A
  apply (A.mp J).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
  exact moebJac t u T U

#print axioms moeb_log_integral
#print axioms moeb_log_L1
end AdS5CFT4.Perturbative.Octagon
