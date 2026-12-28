import AdS5CFT4.Protected.SplitHarmonicAffineIntegral

/-! Evaluate the three actual positive-ray power antiderivatives
at exp(−u), exp(u). This provides independently computed
hyperbolic radial Green-difference data, no harmonic formula
inserted as an assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set MeasureTheory

def angularIntegral(ν u:ℝ):ℂ:=∫t:ℝ in Ioo (-1) 1,((1-t^2:ℝ):ℂ)*angular ν u t
lemma pwr_L1(a:ℂ)(l r:ℝ)(hl:0<l):
    IntegrableOn (pwr a) (Ioo l r):=by
  have C:ContinuousOn (pwr a) (Icc l r):=fun t ht=>
    (pwr_jet a t (hl.trans_le ht.1)).continuousAt.continuousWithinAt
  exact C.integrableOn_Icc.mono_set Ioo_subset_Icc_self
lemma alpha_nonzero(ν:ℝ)(hν:ν≠0):alpha ν≠0:=mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hν)
lemma plusAlpha_ne(ν:ℝ):(1+alpha ν:ℂ)≠0:=by
  intro H
  have R:=congrArg Complex.re H
  simp [alpha,Complex.mul_re] at R
lemma minusAlpha_ne(ν:ℝ):(1-alpha ν:ℂ)≠0:=by
  intro H
  have R:=congrArg Complex.re H
  simp [alpha,Complex.mul_re] at R
theorem exact_affine_endpoints(ν u:ℝ)(hν:ν≠0)(hu:0<u):
    (Real.sinh u:ℂ)^3*angularIntegral ν u=
      -(Complex.exp ((1-alpha ν)*(u:ℂ))-Complex.exp ((1-alpha ν)*(-(u:ℂ))))/(1-alpha ν)+
      2*(Real.cosh u:ℂ)*(Complex.exp ((-alpha ν)*(u:ℂ))-Complex.exp ((-alpha ν)*(-(u:ℂ))))/(-alpha ν)-
      (Complex.exp ((-1-alpha ν)*(u:ℂ))-Complex.exp ((-1-alpha ν)*(-(u:ℂ))))/(-1-alpha ν):=by
  rw [angularIntegral,affine_conv ν u hu]
  let l:=Real.exp (-u)
  let r:=Real.exp u
  have L:0<l:=Real.exp_pos _
  have R:l<r:=Real.exp_lt_exp.mpr (by linarith)
  have E:(∫v:ℝ in Ioo l r,((-v^2+2*Real.cosh u*v-1:ℝ):ℂ)*pwr (-plus ν) v)=
      ∫v:ℝ in Ioo l r,-pwr (-alpha ν) v+2*(Real.cosh u:ℂ)*pwr (-1-alpha ν) v-pwr (-2-alpha ν) v:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    exact power_integrands ν u v (L.trans hv.1)
  change (∫v:ℝ in Ioo l r,((-v^2+2*Real.cosh u*v-1:ℝ):ℂ)*pwr (-plus ν) v)=_
  rw [E]
  have I₁:=pwr_L1 (-alpha ν) l r L
  have I₂:=pwr_L1 (-1-alpha ν) l r L
  have I₃:=pwr_L1 (-2-alpha ν) l r L
  have J1:=integral_sub (I₁.neg.add (I₂.const_mul (2*(Real.cosh u:ℂ)))) I₃
  have J2:=integral_add I₁.neg (I₂.const_mul (2*(Real.cosh u:ℂ)))
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply] at J1 J2
  rw [J1,J2,integral_neg,integral_const_mul,
    pwr_integral (-alpha ν) l r L R (by rw [show -alpha ν+1=1-alpha ν by ring];exact minusAlpha_ne ν),
    pwr_integral (-1-alpha ν) l r L R (by rw [show -1-alpha ν+1= -alpha ν by ring];exact neg_ne_zero.mpr (alpha_nonzero ν hν)),
    pwr_integral (-2-alpha ν) l r L R (by simpa [show -2-alpha ν+1=-(1+alpha ν) by ring] using neg_ne_zero.mpr (plusAlpha_ne ν))]
  rw [show -alpha ν+1=1-alpha ν by ring,show -1-alpha ν+1= -alpha ν by ring,
    show -2-alpha ν+1= -1-alpha ν by ring]
  unfold l r
  simp_rw [pwr_exp,Complex.ofReal_neg]
  ring
def radialGreen(a:ℂ)(u:ℝ):ℂ:=
  Complex.exp (-a*(u:ℂ))*(a*(Real.sinh u:ℂ)+(Real.cosh u:ℂ))/(8*(π:ℂ)^2*(Real.sinh u:ℂ)^3)
lemma exp_sub_one(a:ℂ)(u:ℝ):
    Complex.exp ((1-a)*(u:ℂ))=(Real.exp u:ℂ)*Complex.exp (-a*(u:ℂ)):=by
  rw [show (1-a)*(u:ℂ)=(u:ℂ)+(-a*(u:ℂ)) by ring,Complex.exp_add,←Complex.ofReal_exp]
lemma exp_neg_one(a:ℂ)(u:ℝ):
    Complex.exp ((-1-a)*(u:ℂ))=(Real.exp (-u):ℂ)*Complex.exp (-a*(u:ℂ)):=by
  rw [show (-1-a)*(u:ℂ)=(-(u:ℂ))+(-a*(u:ℂ)) by ring,Complex.exp_add,←Complex.ofReal_neg,←Complex.ofReal_exp]
theorem angular_green_difference(ν u:ℝ)(hν:ν≠0)(hu:0<u):
    angularIntegral ν u=(-16*(π:ℂ)^2)/(alpha ν*(1-alpha ν^2))*
      (radialGreen (alpha ν) u-radialGreen (-alpha ν) u):=by
  have H:=exact_affine_endpoints ν u hν hu
  have S:((Real.sinh u):ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr hu).ne'
  have A:alpha ν≠0:=alpha_nonzero ν hν
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have E:((Real.exp u):ℂ)=(Real.cosh u:ℂ)+(Real.sinh u:ℂ):=by exact_mod_cast (hyperbolic_edges u).2.symm
  have F:((Real.exp (-u)):ℂ)=(Real.cosh u:ℂ)-(Real.sinh u:ℂ):=by exact_mod_cast (hyperbolic_edges u).1.symm
  have J:1-alpha ν^2=(1-alpha ν)*(1+alpha ν):=by ring
  have N:1-alpha ν^2≠0:=by rw [J];exact mul_ne_zero (minusAlpha_ne ν) (plusAlpha_ne ν)
  unfold radialGreen
  rw [show -(-alpha ν)*(u:ℂ)=alpha ν*(u:ℂ) by ring]
  -- Algebra after the actual endpoint integrals, with nonzero
  -- principal exponent and sinh u, no fitted normalization.
  have Z:angularIntegral ν u=((Real.sinh u:ℂ)^3)⁻¹*
      (-(Complex.exp ((1-alpha ν)*(u:ℂ))-Complex.exp ((1-alpha ν)*(-(u:ℂ))))/(1-alpha ν)+
      2*(Real.cosh u:ℂ)*(Complex.exp ((-alpha ν)*(u:ℂ))-Complex.exp ((-alpha ν)*(-(u:ℂ))))/(-alpha ν)-
      (Complex.exp ((-1-alpha ν)*(u:ℂ))-Complex.exp ((-1-alpha ν)*(-(u:ℂ))))/(-1-alpha ν)):=by
    have T:=exact_affine_endpoints ν u hν hu
    rw [←T,inv_mul_cancel_left₀ (pow_ne_zero _ S)]
  rw [Z]
  simp only [←Complex.ofReal_neg,exp_sub_one,exp_neg_one,E,F]
  simp only [neg_neg,←Complex.ofReal_neg] 
  rw [E]
  have Q:(-alpha ν)*((-u:ℝ):ℂ)=alpha ν*(u:ℂ):=by push_cast;ring
  rw [Q]
  have B: -1-alpha ν≠0:=by simpa [show -1-alpha ν=-(1+alpha ν) by ring] using neg_ne_zero.mpr (plusAlpha_ne ν)
  rw [J]
  field_simp [S,A,P,minusAlpha_ne ν,plusAlpha_ne ν,B]
  ring
def splitNormalized(ν u:ℝ):ℂ:=((ν:ℂ)^2/(π:ℂ))*((1+alpha ν)/(2*(π:ℂ)^2))*
  ((1-alpha ν)/(2*(π:ℂ)^2))*splitBoundary ν (Real.exp u)
theorem actual_split_green_difference(ν u:ℝ)(hν:ν≠0)(hu:0<u):
    splitNormalized ν u=Complex.I*(ν:ℂ)/(2*(π:ℂ))*
      (radialGreen (alpha ν) u-radialGreen (-alpha ν) u):=by
  unfold splitNormalized
  rw [angular_conv,zonal,←angularIntegral,angular_green_difference ν u hν hu]
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have A:alpha ν≠0:=alpha_nonzero ν hν
  have J:1-alpha ν^2=(1-alpha ν)*(1+alpha ν):=by ring
  have C:((ν:ℂ)^2/(π:ℂ))*((1+alpha ν)/(2*(π:ℂ)^2))*((1-alpha ν)/(2*(π:ℂ)^2))*
        ((π:ℂ)^2/6)*(3/4:ℂ)*((-16*(π:ℂ)^2)/(alpha ν*(1-alpha ν^2)))=
        Complex.I*(ν:ℂ)/(2*(π:ℂ)):=by
    rw [J]
    field_simp [P,A,plusAlpha_ne ν,minusAlpha_ne ν]
    unfold alpha
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [←C]
  ring
#print axioms exact_affine_endpoints
#print axioms angular_green_difference
#print axioms actual_split_green_difference
end AdS5CFT4.Protected.SplitH
