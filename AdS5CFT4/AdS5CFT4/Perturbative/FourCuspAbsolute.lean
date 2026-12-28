import AdS5CFT4.Perturbative.FourCuspBasel
import AdS5CFT4.Perturbative.MHVFourPointDictionary

/-! # Absolute finite constants, with all cutoff schemes fixed

The massive one-loop amplitude and the two unsubtracted opposite Wilson
exchanges have the same π²/2 square period. The classical radial string
has two missing corners of area π²/6. Constants can move under a change
of local subtractions; the previous square-subtracted test is independent
of additive constants. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Set MeasureTheory Filter Basel Radial
open scoped Topology ENNReal
set_option linter.unusedSimpArgs false
namespace Radial

theorem vertical_section {x : ℝ} (X : 0<x) : Prod.mk x ⁻¹' core=Ioc 0 (height x):=by
  have P : 0<1-exp (-x):=sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  ext y;change (0<x ∧ 0<y ∧ 1≤exp (-x)+exp (-y))↔ 0<y ∧ y≤ -log (1-exp (-x))
  rw [show y≤ -log (1-exp (-x)) ↔ log (1-exp (-x))≤ -y by constructor <;>intro q <;>linarith,
    show log (1-exp (-x))≤ -y ↔ 1-exp (-x)≤exp (-y) by rw [←exp_le_exp (x:=log (1-exp (-x))) (y:= -y),exp_log P]]
  constructor
  · rintro ⟨_,y0,y1⟩;exact ⟨y0,by linarith⟩
  · rintro ⟨y0,y1⟩;exact ⟨X,y0,by linarith⟩

theorem missing_corner : V.real core=π^2/6:=by
  have P : ∀ x ∈ Ioi (0:ℝ), 0≤height x:=by
    intro x X;unfold height;apply neg_nonneg.mpr;exact log_nonpos (by linarith [exp_lt_one_iff.mpr (show -x<0 by exact neg_lt_zero.mpr X)]) (by linarith [exp_pos (-x)])
  have I : IntegrableOn height (Ioi (0:ℝ)):=nonzero_integrable height_period (by positivity)
  have section' (x : ℝ) : volume (Prod.mk x ⁻¹' core)=(Ioi (0:ℝ)).indicator (fun z=>ENNReal.ofReal (height z)) x:=by
    by_cases X : 0<x
    · rw [indicator_of_mem X,vertical_section X,Real.volume_Ioc,sub_zero]
    · rw [indicator_of_notMem X,show (Prod.mk x ⁻¹' core)=∅ by ext y;change (0<x ∧ _)↔False;simp [X],measure_empty]
  have L : V core=ENNReal.ofReal (π^2/6):=by
    rw [Measure.prod_apply core_ms];simp_rw [section'];rw [lintegral_indicator measurableSet_Ioi,←height_period]
    exact (ofReal_integral_eq_lintegral_ofReal I ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall P))).symm
  rw [Measure.real,L,ENNReal.toReal_ofReal (by positivity)]

theorem absolute_area (d e : ℝ) :
    Tendsto (fun r=>area d e r-2*localArea (r+d)-2*localArea (r+e))
      atTop (𝓝 (-(d-e)^2-π^2/3)):=by
  have I:=physical_remainder d e
  rw [missing_corner,show 2*(π^2/6)=π^2/3 by ring] at I
  apply I.congr;intro r;rw [actual_local_area,actual_local_area];ring
end Radial
namespace Wilson

theorem edge_square_profile {t : ℝ} (T : 0<t) : oneEdge 0 t=2*(bose t-bose (2*t)/2):=by
  have P : 1<exp t:=one_lt_exp_iff.mpr T
  have Q : exp t^2-1≠0:=by nlinarith
  rw [inner_eq _ _ T.ne'];unfold xcoord bose;rw [exp_zero]
  rw [show exp (2*t)=exp t^2 by rw [two_mul,exp_add];ring]
  field_simp [(show exp t-1≠0 by linarith),(show 1+exp t≠0 by linarith),Q];ring

theorem edge_square : (∫t,oneEdge 0 t)=π^2/2:=by
  have I:=integral_comp_mul_left_Ioi bose 0 (show 0<(2:ℝ) by norm_num)
  rw [mul_zero,smul_eq_mul,bose_period] at I
  have C : IntegrableOn bose (Ioi (0:ℝ)):=nonzero_integrable bose_period (by positivity)
  have D : IntegrableOn (fun t=>bose (2*t)) (Ioi (0:ℝ)):=nonzero_integrable I (by positivity)
  have H : (∫t in Ioi (0:ℝ),oneEdge 0 t)=π^2/4:=by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x X=>edge_square_profile X),integral_const_mul,
       integral_sub C (D.div_const 2),integral_div,bose_period,I];ring
  have E : (fun t : ℝ=>oneEdge 0 |t|)=oneEdge 0:=by
    funext t;rcases le_or_gt 0 t with T|T
    · rw [abs_of_nonneg T]
    · rw [abs_of_neg T,flip,neg_zero]
  have F:=integral_comp_abs (f:=oneEdge 0)
  rw [E,H] at F;linarith

theorem absolute_exchange (h : ℝ) : (∫ t,oneEdge h t)=(h^2+π^2)/2:=by
  have E:=full_exchange h;rw [edge_square] at E;linarith
end Wilson
namespace Box.Triangle

theorem absolute_amplitude {s t : ℝ} (S : 0<s) (T : 0<t) :
    Tendsto (standard s t) (𝓝[>] 0) (𝓝 ((log (t/s)^2+π^2)/2)):=by
  have E:=physical_IR _ _ S T
  rwa [genuine_box6 S T,Wilson.absolute_exchange] at E
end Box.Triangle

theorem absolute_string {a b : ℝ} (A : 0<a) (B : |b|<1) (tau : ℝ) :
    Tendsto (fun r=> -tau/(2*π)*(Radial.area (dplus a b) (dminus a b) r-
          2*Radial.localArea (r+dplus a b)-2*Radial.localArea (r+dminus a b)))
      atTop (𝓝 (tau/(8*π)*log (T a b/S a b)^2+tau*π/6)):=by
  have E:=(Radial.absolute_area (dplus a b) (dminus a b)).const_mul (-tau/(2*π))
  rw [Radial.shape_angle A B];convert E using 2;field_simp [Real.pi_ne_zero];ring

end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.Triangle.absolute_amplitude
#print axioms AdS5CFT4.Perturbative.FourCusp.absolute_string
