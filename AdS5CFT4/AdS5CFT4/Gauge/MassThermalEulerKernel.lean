import AdS5CFT4.Gauge.SphereShapeEulerIntegral
import AdS5CFT4.Protected.ContactParameters
/-! Exact regular Gauss kernel F(a,a;1;t), 0<a<1, for the relevant
scalar mass deformation. Unlike the spherical shape kernel, this
weight is integrably singular at both ends. Its true beta integral
provides the dominating function, rather than assuming a bounded
kernel, and for a<1/2 the UV limit t→1 is a second finite beta integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
abbrev mu:=SphereShape.mu

def betaWeight(a b u:ℝ):ℝ:=u^(a-1)*(1-u)^(b-1)
lemma betaWeight_eval {a b:ℝ}(ha:0<a)(hb:0<b):
    (∫u,betaWeight a b u ∂mu)=Gamma a*Gamma b/Gamma (a+b):=by
  unfold betaWeight mu SphereShape.mu
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    Protected.Witten.Contact.beta_integral ha hb]
lemma betaWeight_integrable {a b:ℝ}(ha:0<a)(hb:0<b):
    Integrable (betaWeight a b) mu:=by
  by_contra H
  have E:=integral_undef H
  rw [betaWeight_eval ha hb] at E
  exact (div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) 
    (Gamma_pos_of_pos (add_pos ha hb))).ne' E

def kernel(a:ℝ)(n:ℕ)(t u:ℝ):ℝ:=
  u^(a-1+(n:ℝ))*(1-u)^(-a)*(1-t*u)^(-(a+(n:ℝ)))
def integralMode(a:ℝ)(n:ℕ)(t:ℝ):ℝ:=∫u,kernel a n t u ∂mu
lemma kernel_pos(a:ℝ)(n:ℕ){t u:ℝ}(ht:t≤1)(hu:u∈Ioo (0:ℝ) 1):
    0<kernel a n t u:=by
  unfold kernel
  exact mul_pos (mul_pos (rpow_pos_of_pos hu.1 _) (rpow_pos_of_pos (sub_pos.mpr hu.2) _))
    (rpow_pos_of_pos (SphereShape.base_pos ht hu) _)
lemma kernel_measurable(a:ℝ)(n:ℕ)(t:ℝ):Measurable (kernel a n t):=by unfold kernel;fun_prop
lemma kernel_jet(a:ℝ)(n:ℕ){t u:ℝ}(ht:t≤1)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>kernel a n t u) ((a+(n:ℝ))*kernel a (n+1) t u) t:=by
  have B:=SphereShape.base_pos ht hu
  have S:HasDerivAt (fun t:ℝ=>1-t*u) (-u) t:=by
    simpa using ((hasDerivAt_id t).mul_const u).const_sub 1
  have P:=((Real.hasDerivAt_rpow_const (p:=-(a+(n:ℝ))) (Or.inl B.ne')).comp t S).const_mul
      (u^(a-1+(n:ℝ))*(1-u)^(-a))
  apply P.congr_deriv
  unfold kernel
  simp only [Nat.cast_add,Nat.cast_one]
  have E:u^(a-1+(n:ℝ)+1)=u^(a-1+(n:ℝ))*u:=by rw [rpow_add hu.1,rpow_one]
  rw [show a-1+((n:ℝ)+1)=a-1+(n:ℝ)+1 by ring,E,
    show -(a+(n:ℝ))-1= -(a+((n:ℝ)+1)) by ring]
  ring

lemma kernel_local_bound {a s t u:ℝ}(ha:0<a)(sp:0≤s)(hs:s<1)(ht:t≤s)(n:ℕ)
    (hu:u∈Ioo (0:ℝ) 1):
    ‖kernel a n t u‖≤(1-s)^(-(a+(n:ℝ)))*betaWeight a (1-a) u:=by
  have U:0<1-u:=sub_pos.mpr hu.2
  have T:0<1-t*u:=SphereShape.base_pos (ht.trans hs.le) hu
  have P:1-s≤1-t*u:=by
    have H:=mul_le_mul_of_nonneg_right ht hu.1.le
    have J:=mul_le_mul_of_nonneg_left hu.2.le sp
    linarith
  rw [Real.norm_eq_abs,abs_of_pos (kernel_pos a n (ht.trans hs.le) hu)]
  unfold kernel betaWeight
  rw [show 1-a-1= -a by ring,rpow_add hu.1]
  have C:u^(n:ℝ)≤1:=rpow_le_one hu.1.le hu.2.le (Nat.cast_nonneg n)
  have D:(1-t*u)^(-(a+(n:ℝ)))≤(1-s)^(-(a+(n:ℝ))):=
    rpow_le_rpow_of_nonpos (sub_pos.mpr hs) P (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  calc
    _= u^(n:ℝ)*(u^(a-1)*(1-u)^(-a))*(1-t*u)^(-(a+(n:ℝ))):=by ring
    _≤ 1*(u^(a-1)*(1-u)^(-a))*(1-t*u)^(-(a+(n:ℝ))):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C (mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg U.le _))) (rpow_nonneg T.le _)
    _≤ _:=by rw [one_mul,mul_comm];exact mul_le_mul_of_nonneg_right D (mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg U.le _))

lemma kernel_endpoint(a:ℝ){u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    kernel a 0 1 u=betaWeight a (1-2*a) u:=by
  unfold kernel betaWeight
  rw [one_mul,mul_assoc,←rpow_add (sub_pos.mpr hu.2)]
  simp only [Nat.cast_zero,add_zero]
  congr 2;ring
lemma kernel_UV_bound {a t u:ℝ}(ha:0<a)(ht:t≤1)(hu:u∈Ioo (0:ℝ) 1):
    ‖kernel a 0 t u‖≤betaWeight a (1-2*a) u:=by
  rw [Real.norm_eq_abs,abs_of_pos (kernel_pos a 0 ht hu),←kernel_endpoint a hu]
  unfold kernel
  simp only [Nat.cast_zero,add_zero,one_mul]
  have H:1-u≤1-t*u:=by linarith [mul_le_mul_of_nonneg_right ht hu.1.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) H (neg_nonpos.mpr ha.le)) (mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (sub_nonneg.mpr hu.2.le) _))
#print axioms betaWeight_integrable
#print axioms kernel_jet
#print axioms kernel_local_bound
#print axioms kernel_UV_bound
end AdS5CFT4.Gauge.MassThermal
