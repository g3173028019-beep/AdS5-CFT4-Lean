import AdS5CFT4.Localization.SurfaceSphereAnomaly
/-! # Surface-defect sphere modular energy, with the actual transverse cutoff
Normalize the ball radius to one, so e=ε/R. The planar defect extends
along x, transverse polar radius is r, and its Minkowski energy
density is d₂/(36π²r⁴), the Ward normalization of 1812.08745 Eq.3
after Wick rotation. The local ball modular weight is
2π(1−x²−r²)/2. Integrate the actual finite domain  e≤r≤1,
−√(1−r²)≤x≤√(1−r²), with polar measure 2πr. This is the
modular expectation contribution to the sphere entropy, not an
entropy formula deduced without the conformal modular/anomaly input.
No integration of the Taylor expansion past its endpoint is used:
the subtracted residual is an everywhere continuous function.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceModularLog
def g(r:ℝ):ℝ:=sqrt (1-r^2)
def cross(r:ℝ):ℝ:=∫x in (-g r)..g r,1-r^2-x^2
theorem g_sq {r:ℝ}(H:r^2 ≤ 1):g r^2=1-r^2:=by
  unfold g
  exact sq_sqrt (by linarith)
theorem cross_exact {r:ℝ}(H:r^2 ≤ 1):cross r=4/3*g r^3:=by
  unfold cross
  have D(x:ℝ):HasDerivAt (fun t:ℝ ↦t*(1-r^2)-t^3/3) (1-r^2-x^2) x:=by
    convert ((hasDerivAt_id x).mul_const (1-r^2)).sub (((hasDerivAt_id x).pow 3).div_const 3) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq] <;>ring
    · norm_num [id_eq] <;>ring
  have C:Continuous (fun x:ℝ ↦1-r^2-x^2):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦D t) (C.intervalIntegrable _ _)]
  calc _=2*g r*(1-r^2)-2/3*g r^3:=by ring
       _=_:=by rw [←g_sq H];ring
def density(d r:ℝ):ℝ:=d/(36*π^2*r^4)
def energy(d e:ℝ):ℝ:=2*π*(∫r in e..1,2*π*r*density d r*(cross r/2))
def I(e:ℝ):ℝ:=∫r in e..1,g r^3/r^3
def reg(r:ℝ):ℝ:=r*(g r+1/2)/(1+g r)^2
theorem reg_continuous:Continuous reg:=by
  unfold reg g
  have :∀r:ℝ,1+sqrt (1-r^2)≠0:=fun r ↦by positivity
  exact (by fun_prop : Continuous (fun r:ℝ ↦r*(sqrt (1-r^2)+1/2))).div
    (by fun_prop) (fun r ↦pow_ne_zero _ (this r))
theorem energy_exact(d:ℝ){e:ℝ}(E:0 < e)(H:e ≤ 1):energy d e=(2*d/27)*I e:=by
  unfold energy I
  have A:(∫r in e..1,2*π*r*density d r*(cross r/2))=
    ∫r in e..1,(d/(27*π))*(g r^3/r^3):=by
    apply intervalIntegral.integral_congr
    intro r R
    rw [uIcc_of_le H] at R
    have P:0 < r:=lt_of_lt_of_le E R.1
    dsimp only
    rw [cross_exact (show r^2 ≤ 1 by nlinarith [sq_nonneg r, mul_nonneg (sub_nonneg.mpr R.2) (show 0 ≤ 1+r by linarith)])]
    unfold density
    field_simp [P.ne',pi_ne_zero] <;>ring
  rw [A,intervalIntegral.integral_const_mul];field_simp [pi_ne_zero] <;>ring
theorem residual {r:ℝ}(P:0 < r)(H:r ≤ 1):
    g r^3/r^3=(1/r^3-(3/2)/r)+reg r:=by
  have S:g r^2=1-r^2:=g_sq (show r^2 ≤ 1 by nlinarith)
  have G:0 ≤ g r:=sqrt_nonneg _
  have Q:1+g r≠0:=by positivity
  have F:(g r-1)*(1+g r)= -r^2:=by nlinarith
  have Z:(g r^3-1+3/2*r^2)=(g r-1)^2*(g r+1/2):=by
    calc _=g r^3-3/2*g r^2+1/2:=by linarith
         _=_:=by ring
  have T:g r-1= -r^2/(1+g r):=(eq_div_iff Q).mpr F
  rw [T] at Z
  unfold reg
  calc g r^3/r^3=((1-3/2*r^2)+(g r^3-1+3/2*r^2))/r^3:=by ring
       _=_:=by rw [Z];field_simp [Q,P.ne'] <;>ring
theorem exact_integral {e:ℝ}(P:0 < e)(H:e ≤ 1):
    I e=1/(2*e^2)-1/2+(3/2)*log e+(∫r in e..1,reg r):=by
  have posx:∀r∈uIcc e 1,0 < r:=by intro r R;rw [uIcc_of_le H] at R;exact lt_of_lt_of_le P R.1
  have C1:ContinuousOn (fun r:ℝ ↦1/r^3) (uIcc e 1):=
    continuousOn_const.div (continuous_id.pow 3).continuousOn (fun r R ↦pow_ne_zero 3 (posx r R).ne')
  have C2:ContinuousOn (fun r:ℝ ↦(3/2)/r) (uIcc e 1):=
    continuousOn_const.div continuousOn_id (fun r R ↦(posx r R).ne')
  have U:IntervalIntegrable (fun r:ℝ ↦1/r^3) volume e 1:=C1.intervalIntegrable
  have V:IntervalIntegrable (fun r:ℝ ↦(3/2)/r) volume e 1:=C2.intervalIntegrable
  have W:IntervalIntegrable reg volume e 1:=reg_continuous.intervalIntegrable _ _
  have J:(∫r in e..1,1/r^3)=1/(2*e^2)-1/2:=by
    have D(r:ℝ)(R:r∈uIcc e 1):HasDerivAt (fun t:ℝ ↦ -(1:ℝ)/(2*t^2)) (1/r^3) r:=by
      have X:0 < r:=posx r R
      have F:HasDerivAt (fun t:ℝ ↦2*t^2) (4*r) r:=by convert ((hasDerivAt_id r).pow 2).const_mul 2 using 1 <;>simp [Pi.pow_apply,id_eq] <;>ring
      convert (hasDerivAt_const r (-1:ℝ)).fun_div F (by positivity) using 1
      field_simp [X.ne'] <;>ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D U]
    ring
  have K:(∫r in e..1,(3/2)/r)= -(3/2)*log e:=by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos P (by norm_num),log_div one_ne_zero P.ne',log_one]
    ring
  unfold I
  calc (∫r in e..1,g r^3/r^3)=(∫r in e..1,(1/r^3-(3/2)/r)+reg r):=by
         apply intervalIntegral.integral_congr;intro r R
         have T:=posx r R
         rw [uIcc_of_le H] at R
         exact residual T R.2
       _=_:=by rw [intervalIntegral.integral_add (U.sub V) W,intervalIntegral.integral_sub U V,J,K];ring
theorem finite_energy(d:ℝ){e:ℝ}(P:0 < e)(H:e ≤ 1):
    energy d e=d/(27*e^2)-d/27+(d/9)*log e+(2*d/27)*(∫r in e..1,reg r):=by
  rw [energy_exact d P H,exact_integral P H]
  ring
theorem ren_limit(d:ℝ):
    Tendsto (fun e:ℝ ↦energy d e-d/(27*e^2)+(d/9)*log (1/e))
      (𝓝[>] 0) (𝓝 (-d/27+(2*d/27)*(∫r in (0:ℝ)..1,reg r))) :=by
  have T:Continuous (fun e:ℝ ↦∫r in e..1,reg r):=by
    have K:Continuous (fun e:ℝ ↦∫r in (1:ℝ)..e,reg r):=
      continuous_iff_continuousAt.mpr fun e ↦(reg_continuous.integral_hasStrictDerivAt 1 e).hasDerivAt.continuousAt
    have X:(fun e:ℝ ↦∫r in e..1,reg r)=fun e:ℝ ↦ -(∫r in (1:ℝ)..e,reg r):=by funext e;rw [intervalIntegral.integral_symm]
    rw [X];exact K.neg
  have Q:Continuous (fun e:ℝ ↦ -d/27+(2*d/27)*(∫r in e..1,reg r)):=by fun_prop
  apply (Q.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)))] with e P H
  have P':0 < e:=P
  have H':e ≤ 1:=le_of_lt H
  rw [finite_energy d P' H',log_div one_ne_zero P'.ne',log_one]
  ring
/-- If the defect sphere free-energy Euler logarithm is −b/3 log(R/ε),
the independently integrated energy gives the −d₂/9 shift. -/
def entropy_log(b d:ℝ):ℝ:=b/3-d/9
theorem ren_entropy (b d:ℝ):
    Tendsto (fun e:ℝ ↦energy d e+(b/3)*log (1/e)-d/(27*e^2)-entropy_log b d*log (1/e))
      (𝓝[>] 0) (𝓝 (-d/27+(2*d/27)*(∫r in (0:ℝ)..1,reg r))) :=by
  convert ren_limit d using 1
  funext e;unfold entropy_log;ring
#print axioms cross_exact
#print axioms finite_energy
#print axioms ren_limit
#print axioms ren_entropy
end AdS5CFT4.Localization.SurfaceModularLog
