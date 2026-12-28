import AdS5CFT4.Perturbative.KonishiSOvResonantRadial

/-! Exact complex real-axis integral of the other growing χ term.
Its apparent leading zeta-pole numerator vanishes at the first
resonance by a genuine convergent integration-by-parts identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Complex MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def angularAtom(ε h u:ℝ):ℂ:=(resonantZ h u)^2*((radialAtom (ε-1) h u:ℝ):ℂ)
def radialPrimitive(ε h u:ℝ):ℝ:=u*radialAtom ε h u
def radialPrimitiveV(ε h u:ℝ):ℝ:=radialAtom ε h u+2*(ε-1)*(radialAtom ε h u-h^2*radialAtom (ε-1) h u)

theorem radial_step{h:ℝ}(H:0<h)(ε u:ℝ):
    radialAtom ε h u=radialSq h u*radialAtom (ε-1) h u:=by
  unfold radialAtom
  calc
    _=(radialSq h u)^((ε-1-1)+1):=by congr 1;ring
    _=_:=by rw [Real.rpow_add (radial_pos H u),Real.rpow_one,mul_comm]

theorem radialPrimitive_jet(ε:ℝ){h:ℝ}(H:0<h)(u:ℝ):
    HasDerivAt (radialPrimitive ε h) (radialPrimitiveV ε h u) u:=by
  have R:HasDerivAt (radialSq h) (2*u) u:=by
    have R0:HasDerivAt (fun y:ℝ=>y^2) (2*u) u:=by
      convert (hasDerivAt_id u).mul (hasDerivAt_id u) using 1 <;> simp [pow_two] <;> ring <;> (funext y; rfl)
    exact R0.add_const (h^2)
  have D:HasDerivAt (radialAtom ε h) ((ε-1)*(radialSq h u)^(ε-1-1)*(2*u)) u:=
    by
      unfold radialAtom
      apply (R.rpow_const (p:=ε-1) (Or.inl (radial_pos H u).ne')).congr_deriv
      ring
  apply ((hasDerivAt_id u).mul D).congr_deriv
  unfold radialPrimitiveV
  simp only [id_eq,one_mul]
  change radialAtom ε h u+u*((ε-1)*radialAtom (ε-1) h u*(2*u))=_
  rw [radial_step H ε u]
  unfold radialSq
  ring

theorem radialPrimitive_limit{ε h:ℝ}(E:ε≤0)(H:0<h){l:Filter ℝ}
    (L:Tendsto (fun u:ℝ=>|u|) l atTop):
    Tendsto (radialPrimitive ε h) l (𝓝 0):=by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp L)
  filter_upwards [L.eventually (eventually_ge_atTop (1:ℝ))] with u U
  have U0 : 0 < |u| :=lt_of_lt_of_le zero_lt_one U
  have R:1≤radialSq h u:=by unfold radialSq;rw [←sq_abs u];nlinarith [sq_nonneg h]
  have T:radialAtom ε h u≤(radialSq h u)⁻¹:=by
    unfold radialAtom
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le R (show ε-1≤-1 by linarith)
  unfold radialPrimitive
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (radialAtom_nonneg _ _ _)]
  change |u| *radialAtom ε h u ≤ |u|⁻¹
  exact (mul_le_mul_of_nonneg_left T U0.le).trans (by
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (radial_pos H u) U0]
    unfold radialSq;rw [←sq_abs u];nlinarith [sq_nonneg h])

theorem actual_radial_IBP{ε h:ℝ}(E:ε≤0)(H:0<h):
    2*(1-ε)*h^2*radialMass (ε-1) h=(1-2*ε)*radialMass ε h:=by
  have I:=radialAtom_L1 E H
  have J:=radialAtom_L1 (show ε-1≤0 by linarith) H
  have K:Integrable (radialPrimitiveV ε h):=I.add ((I.sub (J.const_mul (h^2))).const_mul (2*(ε-1)))
  have T:=integral_of_hasDerivAt_of_tendsto (radialPrimitive_jet ε H) K
    (radialPrimitive_limit E H tendsto_abs_atBot_atTop) (radialPrimitive_limit E H tendsto_abs_atTop_atTop)
  have J0:Integrable (fun u=>h^2*radialAtom (ε-1) h u):=J.const_mul _
  have J1:Integrable (fun u=>radialAtom ε h u-h^2*radialAtom (ε-1) h u):=I.sub J0
  unfold radialPrimitiveV at T
  rw [integral_add I (J1.const_mul _),integral_const_mul,
    integral_sub I J0,integral_const_mul,sub_self] at T
  unfold radialMass
  linear_combination T

theorem angularAtom_L1{ε h:ℝ}(E:ε≤0)(H:0<h):Integrable (angularAtom ε h):=by
  have C:Continuous (angularAtom ε h):=by
    unfold angularAtom
    apply (show Continuous (fun u:ℝ=>(resonantZ h u)^2) by unfold resonantZ;fun_prop).mul
    exact Complex.continuous_ofReal.comp (radialAtom_cont (ε-1) H)
  apply (radialAtom_L1 E H).mono' C.aestronglyMeasurable
  apply ae_of_all;intro u
  unfold angularAtom
  rw [norm_mul,norm_pow,shifted_normSq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialAtom_nonneg _ _ _)]
  exact (radial_step H ε u).symm.le

theorem angular_re(ε h u:ℝ):
    (angularAtom ε h u).re=(u^2-h^2)*radialAtom (ε-1) h u:=by
  unfold angularAtom resonantZ
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two] <;> ring <;> simp

theorem angular_im(ε h u:ℝ):
    (angularAtom ε h u).im=2*h*u*radialAtom (ε-1) h u:=by
  unfold angularAtom resonantZ
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two] <;> ring <;> simp

theorem angular_re_identity{h:ℝ}(H:0<h)(ε u:ℝ):
    (angularAtom ε h u).re=radialAtom ε h u-2*h^2*radialAtom (ε-1) h u:=by
  rw [angular_re,radial_step H ε u]
  unfold radialSq
  ring

theorem angular_im_integral_zero{ε h:ℝ}(E:ε≤0)(H:0<h):
    (∫u:ℝ,(angularAtom ε h u).im)=0:=by
  have O:∀u:ℝ,(angularAtom ε h (-u)).im=-(angularAtom ε h u).im:=by
    intro u
    rw [angular_im,angular_im]
    simp [radialAtom,radialSq] <;> ring
  have T:=integral_neg_eq_self (fun u:ℝ=>(angularAtom ε h u).im) volume
  simp_rw [O,integral_neg] at T
  linarith

theorem actual_angular_mass{ε h:ℝ}(E:ε≤0)(H:0<h):
    (∫u:ℝ,angularAtom ε h u)=((ε/(1-ε)*radialMass ε h:ℝ):ℂ):=by
  have I:=radialAtom_L1 E H
  have J:=radialAtom_L1 (show ε-1≤0 by linarith) H
  have K:=actual_radial_IBP E H
  have R:(∫u:ℝ,(angularAtom ε h u).re)=(∫u:ℝ,angularAtom ε h u).re:=integral_re (angularAtom_L1 E H)
  have V:(∫u:ℝ,(angularAtom ε h u).im)=(∫u:ℝ,angularAtom ε h u).im:=integral_im (angularAtom_L1 E H)
  apply Complex.ext
  · rw [←R,Complex.ofReal_re]
    simp_rw [angular_re_identity H]
    rw [integral_sub I (J.const_mul _),integral_const_mul]
    change radialMass ε h-2*h^2*radialMass (ε-1) h=_
    have N:1-ε≠0:=by linarith
    field_simp [N]
    linear_combination -K
  · rw [←V,Complex.ofReal_im,angular_im_integral_zero E H]

#print axioms actual_radial_IBP
#print axioms actual_angular_mass
end AdS5CFT4.Perturbative.KonishiSOv
