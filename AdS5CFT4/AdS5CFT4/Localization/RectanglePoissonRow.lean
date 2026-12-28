import AdS5CFT4.Localization.RectanglePoissonChart
/-! # Conditional arbitrary rectangle equals the independent Poisson row
The Borel density comes from the literal measured original
Gaussian residues and the physical two-coupling Laplacian.
The modular row is the signed B₂ Schwinger integral prescribed
by the independent lattice-theta Fourier Gaussian transform.
The exact positive-axis chart, both branches, integrability,
and the actual change of variables are proved below. The
global all-Young reduction remains an explicit conjecture.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice InstantonRectangle

def row(p q Y r:ℝ):ℝ:=e (X p q Y) (phi p q r)*B₂ (r^2)
def schwinger(p q Y:ℝ):ℝ:=∫t in Ioi (0:ℝ),B₂ t/sqrt t*exp (-Y*(p^2*t+q^2/t))
theorem B2_sq_bound(r:ℝ):|B₂ (r^2)| ≤48/(1+r^2):=by
  unfold B₂
  rw [abs_div,abs_of_pos (by positivity:(0:ℝ)<(1+r^2)^5),div_le_iff₀ (by positivity)]
  rw [show 48/(1+r^2)*(1+r^2)^5=48*(1+r^2)^4 by field_simp [show 1+r^2≠0 by positivity] <;>ring]
  apply (abs_le.mpr ?_)
  constructor <;>apply sub_nonneg.mp <;>ring_nf <;>positivity

theorem row_int(p q Y:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    IntegrableOn (row p q Y) (Ioi (0:ℝ)):=by
  have T:0 < X p q Y:=by unfold X;positivity
  apply ((integrable_inv_one_add_sq.const_mul (48:ℝ)).integrableOn).mono'
    (by apply Measurable.aestronglyMeasurable;unfold row e phi B₂;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R0
  unfold row
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < e (X p q Y) (phi p q r) from exp_pos _)]
  have E:e (X p q Y) (phi p q r)≤1:=by
    unfold e
    rw [←exp_zero,exp_le_exp]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T.le) (sq_nonneg _)
  calc
    _≤|B₂ (r^2)|:=by simpa using mul_le_mul_of_nonneg_right E (abs_nonneg _)
    _≤_:=by simpa [div_eq_mul_inv] using B2_sq_bound r

theorem mirror_row(p q Y r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):
    row p q Y (mirror p q r)=e (X p q Y) (phi p q r)*B₂ ((mirror p q r)^2):=by
  unfold row;rw [mirror_phi p q r P Q R0];unfold e;rw [neg_sq]

theorem mirror_int(p q Y:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    IntegrableOn (fun r↦mJac p q r*row p q Y (mirror p q r)) (Ioi (0:ℝ)):=by
  have D(r:ℝ)(R0:r∈Ioi (0:ℝ)):= (mirror_D p q r P Q R0.out).hasDerivWithinAt (s:=Ioi (0:ℝ))
  have E:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi D (mirror_inj p q P Q) (row p q Y)
  rw [mirror_image p q P Q] at E
  apply ((E.mp (row_int p q Y P Q Y0)).congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R0
  simp only [smul_eq_mul,abs_neg,abs_of_pos (mirrorJac_pos p q r P Q R0.out)]

theorem mirror_integral(p q Y:ℝ)(P:0<p)(Q:0<q):
    (∫r in Ioi (0:ℝ),mJac p q r*row p q Y (mirror p q r))=∫r in Ioi (0:ℝ),row p q Y r:=by
  have D(r:ℝ)(R0:r∈Ioi (0:ℝ)):= (mirror_D p q r P Q R0.out).hasDerivWithinAt (s:=Ioi (0:ℝ))
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi D (mirror_inj p q P Q) (row p q Y)
  rw [mirror_image p q P Q] at E
  rw [E]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r R0
  simp only [smul_eq_mul,abs_neg,abs_of_pos (mirrorJac_pos p q r P Q R0.out)]

theorem pullback_row(p q Y:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    (∫u:ℝ,e (X p q Y) u*R (a p q) u)=2*∫r in Ioi (0:ℝ),row p q Y r:=by
  have D(r:ℝ)(R0:r∈Ioi (0:ℝ)):= (phi_D p q r P Q R0.out).hasDerivWithinAt (s:=Ioi (0:ℝ))
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi D (phi_inj p q P Q)
    (fun u:ℝ↦e (X p q Y) u*R (a p q) u)
  rw [phi_image p q P Q,setIntegral_univ] at E
  rw [E]
  calc
    _=∫r in Ioi (0:ℝ),row p q Y r + mJac p q r*row p q Y (mirror p q r):=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r R0
      change |dphi p q r| • (e (X p q Y) (phi p q r)*R (a p q) (phi p q r))= row p q Y r+mJac p q r*row p q Y (mirror p q r)
      rw [smul_eq_mul,abs_of_pos (dphi_pos p q r P Q R0.out),mirror_row p q Y r P Q R0.out]
      calc
        _=e (X p q Y) (phi p q r)*(R (a p q) (phi p q r)*dphi p q r):=by ring
        _=_:=by rw [independent_row_identity p q r P Q R0.out];unfold row;ring
    _=_:=by
      rw [integral_add (row_int p q Y P Q Y0) (mirror_int p q Y P Q Y0),mirror_integral p q Y P Q];ring

theorem phi_action(p q Y r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):
    X p q Y*(phi p q r)^2=Y*(p^2*r^2+q^2/r^2-2*p*q):=by
  unfold X phi
  field_simp [show p+q≠0 by positivity,R0.ne'] <;>ring

theorem row_to_schwinger(p q Y:ℝ)(P:0<p)(Q:0<q):
    exp (-2*p*q*Y)*2*(∫r in Ioi (0:ℝ),row p q Y r)=schwinger p q Y:=by
  have H:=integral_comp_rpow_Ioi (fun t:ℝ↦B₂ t/sqrt t*exp (-Y*(p^2*t+q^2/t))) (p:=(2:ℝ)) (by norm_num)
  unfold schwinger
  rw [←H,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r R0
  have R1:=R0.out
  change exp (-2*p*q*Y)*2*(e (X p q Y) (phi p q r)*B₂ (r^2))=(|2| *r^(2-1:ℝ)) • (B₂ (r^2)/sqrt (r^2)*exp (-Y*(p^2*r^2+q^2/r^2)))
  unfold e
  rw [show -X p q Y*(phi p q r)^2= -(X p q Y*(phi p q r)^2) by ring,phi_action p q Y r P Q R1]
  simp only [Real.rpow_two,Real.rpow_one,Real.sqrt_sq R1.le,smul_eq_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
  rw [show -Y*(p^2*r^2+q^2/r^2)= -2*p*q*Y+ -(Y*(p^2*r^2+q^2/r^2-2*p*q)) by ring,exp_add]
  field_simp [R1.ne'] <;>norm_num <;>ring

/-- Every ordered positive divisor pair of a conditional rectangle
sector; the entire original analytic Gaussian coefficient is
matched to its independent modular Schwinger contribution. -/
theorem actual_rectangle_row(p q Y:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    exp (-2*p*q*Y)*amplitude p q Y=pref Y*schwinger p q Y:=by
  rw [amplitude_borel p q Y P Q Y0,pullback_row p q Y P Q Y0]
  calc
    _=pref Y*(exp (-2*p*q*Y)*2*(∫r in Ioi (0:ℝ),row p q Y r)):=by ring
    _=_:=by rw [row_to_schwinger p q Y P Q]
#print axioms pullback_row
#print axioms row_to_schwinger
#print axioms actual_rectangle_row
end AdS5CFT4.Localization.RectangleBorel
