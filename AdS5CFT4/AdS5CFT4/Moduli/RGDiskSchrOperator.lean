import AdS5CFT4.Moduli.RGDiskConformal
/-! Real TT proper-coordinate equation → conformal coordinate →
Schrödinger normal form, using the actual coordinate derivatives,
not an analogy between two potentials. The physical TT Einstein
equation was independently derived in RGShearEinstein. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Filter Set
open scoped Topology
def uc(L a z:ℝ):ℝ:=proper L (xc L a z)
theorem uc_positive {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):0<uc L a z:=by
  unfold uc
  have x:=xc_pos L a z
  have xl:=xc_lt lp ap zp
  rw [←proper_zero L]
  exact proper_strict lp ⟨le_rfl,zero_lt_one⟩ ⟨x.le,xl⟩ x
theorem conformal_X {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    flowX L (uc L a z)=xc L a z:=by
  have h:=flowX_spec lp (uc_positive lp ap zp)
  have x:=xc_pos L a z
  have xl:=xc_lt lp ap zp
  exact (proper_strict lp).injOn ⟨h.1.1.le,h.1.2⟩ ⟨x.le,xl⟩ h.2
theorem conformal_A {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    A L a (uc L a z)=AC L a z:=by
  unfold A;rw [conformal_X lp ap zp,actual_warp_conformal lp ap zp]
theorem conformal_A1 {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    AC1 L a z= -exp (AC L a z)*speedA L (uc L a z):=by
  have h: (fun t=>A L a (uc L a t))=ᶠ[𝓝 z] AC L a:=(eventually_gt_nhds zp).mono (fun t ht=>conformal_A lp ap ht)
  have d:= ((A_jet (a:=a) lp (uc_positive lp ap zp)).comp z (conformal_lapse lp ap zp )).congr_of_eventuallyEq h.symm
  have e:AC1 L a z=speedA L (uc L a z)*(-exp (AC L a z)):=(AC_jet lp ap zp).unique d
  rw [e];ring
def Y(L a:ℝ)(h:ℝ→ℝ)(z:ℝ):ℝ:=h (uc L a z)
def Y1(L a:ℝ)(h1:ℝ→ℝ)(z:ℝ):ℝ:= -exp (AC L a z)*h1 (uc L a z)
def Y2(L a z h1 h2:ℝ):ℝ:=exp (2*AC L a z)*h2-exp (AC L a z)*AC1 L a z*h1
theorem actual_mode_pullback {L a z:ℝ}{h h1:ℝ→ℝ}{h2:ℝ}
    (lp:0<L)(ap:0<a)(zp:0<z)
    (d:HasDerivAt h (h1 (uc L a z)) (uc L a z))(d1:HasDerivAt h1 h2 (uc L a z)):
    HasDerivAt (Y L a h) (Y1 L a h1 z) z ∧
      HasDerivAt (Y1 L a h1) (Y2 L a z (h1 (uc L a z)) h2) z:=by
  constructor
  · apply (d.comp z (conformal_lapse lp ap zp)).congr_deriv
    unfold Y1;ring
  · have dA:=(AC_jet lp ap zp).exp.neg
    have dh:=d1.comp z (conformal_lapse lp ap zp)
    apply (dA.fun_mul dh).congr_deriv
    unfold Y2
    rw [two_mul,exp_add];simp only [Function.comp_apply,Pi.neg_apply];ring
theorem physical_TT_to_conformal {L a z p q H m:ℝ}(lp:0<L)(ap:0<a)(zp:0<z)
    (eq:q+4*speedA L (uc L a z)*p+m^2*exp (-2*A L a (uc L a z))*H=0):
    Y2 L a z p q+3*AC1 L a z*(-exp (AC L a z)*p)+m^2*H=0:=by
  rw [conformal_A lp ap zp] at eq
  unfold Y2
  rw [conformal_A1 lp ap zp]
  have e:exp (2*AC L a z)*exp (-2*AC L a z)=1:=by rw [←exp_add,show 2*AC L a z+-2*AC L a z=0 by ring,exp_zero]
  have h:exp (2*AC L a z)=exp (AC L a z)^2:=by rw [two_mul,exp_add,pow_two]
  rw [h] at e ⊢
  linear_combination exp (AC L a z)^2*eq-m^2*H*e
def Ψweight(L a z:ℝ):ℝ:=exp (-(3/2)*AC L a z)
def ψmode(L a:ℝ)(ψ:ℝ→ℝ)(z:ℝ):ℝ:=Ψweight L a z*ψ z
def ψmode1(L a:ℝ)(ψ ψ1:ℝ→ℝ)(z:ℝ):ℝ:=Ψweight L a z*(ψ1 z-3/2*AC1 L a z*ψ z)
def ψmode2(L a z p p1 p2:ℝ):ℝ:=Ψweight L a z*(p2-3*AC1 L a z*p1+
    (9/4*AC1 L a z^2-3/2*AC2 L a z)*p)
theorem ψweight_jet {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    HasDerivAt (Ψweight L a) (-(3/2)*AC1 L a z*Ψweight L a z) z:=by
  apply (((AC_jet lp ap zp).const_mul (-(3/2))).exp).congr_deriv
  unfold Ψweight;ring
theorem actual_normal_form {L a z:ℝ}{ψ ψ1:ℝ→ℝ}{ψ2:ℝ}
    (lp:0<L)(ap:0<a)(zp:0<z)(d:HasDerivAt ψ (ψ1 z) z)(d1:HasDerivAt ψ1 ψ2 z):
    HasDerivAt (ψmode L a ψ) (ψmode1 L a ψ ψ1 z) z ∧
    HasDerivAt (ψmode1 L a ψ ψ1) (ψmode2 L a z (ψ z) (ψ1 z) ψ2) z:=by
  constructor
  · apply ((ψweight_jet lp ap zp).fun_mul d).congr_deriv
    unfold ψmode1;ring
  · apply ((ψweight_jet lp ap zp).fun_mul (d1.fun_sub ((((AC1_jet lp ap zp).const_mul (3/2)).fun_mul d)))).congr_deriv
    unfold ψmode2;ring
theorem true_Schrodinger_equiv(L a z p p1 p2 m:ℝ):
    ψmode2 L a z p p1 p2+3*AC1 L a z*(Ψweight L a z*(p1-3/2*AC1 L a z*p))+
      m^2*Ψweight L a z*p=0 ↔ p2+(m^2-schrodinger L a z)*p=0:=by
  have e:ψmode2 L a z p p1 p2+3*AC1 L a z*(Ψweight L a z*(p1-3/2*AC1 L a z*p))+
      m^2*Ψweight L a z*p=Ψweight L a z*(p2+(m^2-schrodinger L a z)*p):=by unfold ψmode2 schrodinger;ring
  rw [e,mul_eq_zero]
  simp [Ψweight]
#print axioms conformal_A1
#print axioms actual_mode_pullback
#print axioms physical_TT_to_conformal
#print axioms actual_normal_form
#print axioms true_Schrodinger_equiv
end AdS5CFT4.Moduli.RGWall.Disk.CB
