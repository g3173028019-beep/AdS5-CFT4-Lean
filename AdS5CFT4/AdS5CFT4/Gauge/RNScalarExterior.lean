import AdS5CFT4.Moduli.D3ExtremalThroat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Static quadratic action of a homogeneous charged complex scalar
on the actual extremal RN-AdS5 exterior. Starting from the
original ingoing metric and gauge potential, the static coordinate
pullback has diagonal metric (−F,F⁻¹,u²/L² I₃); a local gauge
primitive removes the radial electric-potential term. The full
five-dimensional measure and actual covariant time derivative give
the radial quadratic integrand. The static negativity criterion
is NOT an assertion of a dynamical frequency or a nonlinear hair. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Matrix Set MeasureTheory
open scoped Interval Topology
open AdS5CFT4.Moduli.Charge
def exteriorF (L H a u:ℝ):ℝ:=blackF L (horizonM L H a) a u
def Aphys (L H a u:ℝ):ℝ:=phi H a u/L
def throatB (L H u:ℝ):ℝ:=(u+H)^2*(u^2+2*H^2)/(L^2*u^4)
def throatC (L H a u:ℝ):ℝ:=a*(u+H)/(L*H^2*u^2)
theorem B_positive {L H u:ℝ} (lp:0<L) (hp:0<H) (up:0<u):0<throatB L H u:=by unfold throatB;positivity
theorem true_factor_F {L H u a:ℝ} (lp:0<L) (hp:0<H) (up:0<u) (ext:a^2*L^2=6*H^6):
    exteriorF L H a u=(u-H)^2*throatB L H u:=by
  rw [exteriorF,extremal_factor lp hp ext up]
  unfold throatB
  ring
theorem true_factor_A {L H u a:ℝ} (lp:0<L) (hp:0<H) (up:0<u):
    Aphys L H a u=(u-H)*throatC L H a u:=by
  unfold Aphys throatC phi
  field_simp [lp.ne',hp.ne',up.ne'] <;>ring
theorem exterior_positive {L H u a:ℝ} (lp:0<L) (hp:0<H) (h:H<u) (ext:a^2*L^2=6*H^6):
    0<exteriorF L H a u:=by
  rw [true_factor_F lp hp (hp.trans h) ext]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr h)) (B_positive lp hp (hp.trans h))
theorem static_pullback {F:ℝ} (Fp:0<F) (dt du:ℝ):
    -F*(dt+du/F)^2+2*(dt+du/F)*du= -F*dt^2+du^2/F:=by
  field_simp [Fp.ne'] <;> ring
def staticGaugeFunction (L H a u0:ℝ):ℝ→ℝ:=fun u=>∫r in u0..u,-Aphys L H a r/exteriorF L H a r
theorem actual_static_gauge {L H a u0 u:ℝ} (lp:0<L) (hp:0<H) (h0:H<u0) (h:H<u)
    (ext:a^2*L^2=6*H^6):
    HasDerivAt (staticGaugeFunction L H a u0) (-Aphys L H a u/exteriorF L H a u) u:=by
  have C:ContinuousOn (fun r=> -Aphys L H a r/exteriorF L H a r) (Ioi H):=by
    have U:ContinuousOn (fun r:ℝ=>r) (Ioi H):=continuous_id.continuousOn
    have N(k:ℕ)(r:ℝ)(hr:r∈Ioi H):r^k≠0:=pow_ne_zero _ (hp.trans hr).ne'
    have CA:ContinuousOn (Aphys L H a) (Ioi H):=by
      unfold Aphys phi
      exact (continuousOn_const.sub (continuousOn_const.div (U.pow 2) (N 2))).div_const L
    have CF:ContinuousOn (exteriorF L H a) (Ioi H):=by
      unfold exteriorF blackF
      have P:ContinuousOn (fun r:ℝ=>a^2/(3*r^4)) (Ioi H):=
        continuousOn_const.div ((U.pow 4).const_mul 3) (fun r hr=>mul_ne_zero (by norm_num : (3:ℝ)≠0) (N 4 r hr))
      exact (((U.pow 2).div_const (L^2)).sub (continuousOn_const.div (U.pow 2) (N 2))).add P
    exact CA.neg.div CF (fun r hr=>(exterior_positive lp hp hr ext).ne')
  have J:IntervalIntegrable (fun r=> -Aphys L H a r/exteriorF L H a r) volume u0 u:=by
    apply ContinuousOn.intervalIntegrable
    exact C.mono (by
      intro r hr
      rw [uIcc,Set.mem_Icc] at hr
      exact (lt_min h0 h).trans_le hr.1)
  have Cu:ContinuousAt (fun r=> -Aphys L H a r/exteriorF L H a r) u:=C.continuousAt (Ioi_mem_nhds h)
  have M:Measurable (fun r=> -Aphys L H a r/exteriorF L H a r):=by
    unfold Aphys phi exteriorF blackF
    fun_prop
  unfold staticGaugeFunction
  exact intervalIntegral.integral_hasDerivAt_right J M.aestronglyMeasurable.stronglyMeasurableAtFilter Cu
theorem gauge_pullback {L H a u0 u:ℝ} (lp:0<L) (hp:0<H) (h0:H<u0) (h:H<u)
    (ext:a^2*L^2=6*H^6) (dt du:ℝ):
    Aphys L H a u*(dt+du/exteriorF L H a u)+deriv (staticGaugeFunction L H a u0) u*du=Aphys L H a u*dt:=by
  rw [(actual_static_gauge lp hp h0 h ext).deriv]
  ring
def staticGram (L u F:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal ![-F,F⁻¹,u^2/L^2,u^2/L^2,u^2/L^2]
def staticInverse (L u F:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal ![-F⁻¹,F,L^2/u^2,L^2/u^2,L^2/u^2]
theorem static_inverse {L u F:ℝ} (lp:0<L) (up:0<u) (Fp:0<F):
    staticGram L u F*staticInverse L u F=1:=by
  rw [staticGram,staticInverse,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [Matrix.diagonal_apply,Matrix.one_apply] <;>
    field_simp [lp.ne',up.ne',Fp.ne'] <;>ring
theorem actual_volume {L u F:ℝ} (lp:0<L) (up:0<u) (Fp:0<F):
    sqrt (-(staticGram L u F).det)=u^3/L^3:=by
  rw [staticGram,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have E: F*(F⁻¹*(u^2/L^2*(u^2/L^2*(u^2/L^2))))=(u^3/L^3)^2:=by
    field_simp [lp.ne',Fp.ne'] <;>ring
  rw [E,sqrt_sq (by positivity)]
def covTime (q A value:ℝ):ℂ:=deriv (fun _:ℝ=>(value:ℂ)) 0-Complex.I*(q*A*value:ℝ)
theorem time_norm_sq (q A value:ℝ):‖covTime q A value‖^2=q^2*A^2*value^2:=by
  unfold covTime
  rw [deriv_const,zero_sub,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring
def scalarCovJet (q A value slope:ℝ) (i:Fin 5):ℂ:=
  if i=0 then covTime q A value else if i=1 then slope else 0
def rawDensity (L u F q A M2 value slope:ℝ):ℝ:=
  sqrt (-(staticGram L u F).det)*
    ((∑i:Fin 5,staticInverse L u F i i * ‖scalarCovJet q A value slope i‖^2)+M2*value^2)
def radialDensity (L H a q M2 u value slope:ℝ):ℝ:=
  u^3/L^3*(exteriorF L H a u*slope^2+
    (M2-q^2*(Aphys L H a u)^2/exteriorF L H a u)*value^2)
theorem true_original_density {L H a u:ℝ} (lp:0<L) (hp:0<H) (h:H<u)
    (ext:a^2*L^2=6*H^6) (q M2 value slope:ℝ):
    rawDensity L u (exteriorF L H a u) q (Aphys L H a u) M2 value slope=radialDensity L H a q M2 u value slope:=by
  unfold rawDensity
  rw [actual_volume lp (hp.trans h) (exterior_positive lp hp h ext)]
  simp only [Fin.sum_univ_succ,staticInverse,Matrix.diagonal_apply,ite_true,scalarCovJet]
  norm_num [time_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold radialDensity
  ring
def reducedPotential (L H a q M2 u:ℝ):ℝ:=M2-q^2*(throatC L H a u)^2/throatB L H u
theorem true_reduced_density {L H a u:ℝ} (lp:0<L) (hp:0<H) (h:H<u)
    (ext:a^2*L^2=6*H^6) (q M2 value slope:ℝ):
    radialDensity L H a q M2 u value slope=u^3/L^3*((u-H)^2*throatB L H u*slope^2+
      reducedPotential L H a q M2 u*value^2):=by
  unfold radialDensity reducedPotential
  rw [true_factor_F lp hp (hp.trans h) ext,true_factor_A lp hp (hp.trans h)]
  field_simp [(sub_pos.mpr h).ne',(B_positive lp hp (hp.trans h)).ne'] <;>ring
theorem throat_coefficients {L H a:ℝ} (lp:0<L) (hp:0<H):
    throatB L H H=12/L^2 ∧ throatC L H a H=2*a/(L*H^3):=by
  unfold throatB throatC
  constructor <;>field_simp [lp.ne',hp.ne'] <;>ring
def betaIR (L H a q M2:ℝ):ℝ:=1/4+reducedPotential L H a q M2 H/throatB L H H
theorem physical_BF_factor {L H a:ℝ} (lp:0<L) (hp:0<H) (ext:a^2*L^2=6*H^6) (q M2:ℝ):
    betaIR L H a q M2=1/4+L^2*M2/12-q^2/6:=by
  have ⟨B,C⟩:=throat_coefficients (a:=a) lp hp
  have E:(throatC L H a H/throatB L H H)^2=(eIR L H a)^2:=by
    rw [B,C]
    unfold eIR ellSq
    field_simp [lp.ne',hp.ne'] <;>ring
  have E0:(throatC L H a H/throatB L H H)^2=1/6:=E.trans (universal_IR_field lp hp ext)
  calc betaIR L H a q M2=1/4+M2/throatB L H H-q^2*(throatC L H a H/throatB L H H)^2:=by
         unfold betaIR reducedPotential
         ring
       _=_:=by rw [E0,B];field_simp [lp.ne'] <;>ring
#print axioms actual_static_gauge
#print axioms true_original_density
#print axioms true_reduced_density
#print axioms physical_BF_factor
end AdS5CFT4.Gauge.RNScalar

