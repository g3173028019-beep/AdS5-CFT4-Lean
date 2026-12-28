import AdS5CFT4.Gauge.STUSumRuleMetric
/-! Actual Euclideanized tensor quadratic action weights
sqrt(det g) g^{ζζ} and sqrt(det g) g^{tt}; the minimal tensor
equation was independently checked for the full STU geometry.
Keep even the exact polynomial pullback's radial lapse R, whose
true jet of order ζ⁴ is unity. Thus no spurious trace term from
assuming exact FG when only its UV coefficients have been found. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.RenyiDisplacement
def Uspace(Q:Charge)(M u:ℝ):ℝ:=space Q (alpha Q) (beta Q M) u
def Utime(Q:Charge)(M u:ℝ):ℝ:=timeAbs Q M (alpha Q) (beta Q M) u
def Urad(Q:Charge)(M u:ℝ):ℝ:=radial Q M (alpha Q) (beta Q M) u
def UVvol(Q:Charge)(M u:ℝ):ℝ:=sqrt (Utime Q M u*(Uspace Q M u)^3*Urad Q M u)
def radiusWeight(Q:Charge)(M u:ℝ):ℝ:=UVvol Q M u/Urad Q M u
def clockWeight(Q:Charge)(M u:ℝ):ℝ:=UVvol Q M u/Utime Q M u
def radial4(Q:Charge)(M:ℝ):ℝ:=(-a4 Q M+3*b4 Q M)/2
def clock4(Q:Charge)(M:ℝ):ℝ:=(a4 Q M+3*b4 Q M)/2
theorem Uvol_jet(Q:Charge)(M:ℝ):Jet2 (UVvol Q M) 1 0 (radial4 Q M):=by
  have X:Jet2 (Uspace Q M) 1 0 (b4 Q M):=actual_FG_space Q M
  have T:Jet2 (Utime Q M) 1 0 (-a4 Q M):=actual_FG_time Q M
  have R:Jet2 (Urad Q M) 1 0 0:=actual_FG_coefficient_choice Q M
  have H:Jet2 (fun u=>Utime Q M u*(Uspace Q M u)^3*Urad Q M u) 1 0 (-a4 Q M+3*b4 Q M):=by
    convert (T.mul (X.sq.mul X)).mul R using 1
    · funext u;ring
    all_goals ring
  unfold UVvol radial4
  convert H.squareRoot (by norm_num:0<(1:ℝ)) using 1 <;>norm_num
theorem actual_radial_weight(Q:Charge)(M:ℝ):Jet2 (radiusWeight Q M) 1 0 (radial4 Q M):=by
  unfold radiusWeight
  exact (by convert (Uvol_jet Q M).unitDivide (show Jet2 (Urad Q M) 1 0 0 from actual_FG_coefficient_choice Q M) using 1 <;>ring)
theorem actual_clock_weight(Q:Charge)(M:ℝ):Jet2 (clockWeight Q M) 1 0 (clock4 Q M):=by
  unfold clockWeight
  convert (Uvol_jet Q M).unitDivide (show Jet2 (Utime Q M) 1 0 (-a4 Q M) from actual_FG_time Q M) using 1 <;>simp [radial4,clock4] <;>ring
/-- Actual metric determinant and two inverse components in the Euclidean
diagonal chart at ζ>0. The physical minimal Einstein tensor mode uses
these weights, as in the prior STUTensorMetric/Normalization proof. -/
def diagMetric(Q:Charge)(M ζ:ℝ):Fin 5→ℝ:= ![Utime Q M (ζ^2)/ζ^2,Urad Q M (ζ^2)/ζ^2,Uspace Q M (ζ^2)/ζ^2,Uspace Q M (ζ^2)/ζ^2,Uspace Q M (ζ^2)/ζ^2]
theorem actual_kinetic {Q:Charge}{M ζ:ℝ}(zp:0<ζ)
    (T:0<Utime Q M (ζ^2))(R:0<Urad Q M (ζ^2))(X:0<Uspace Q M (ζ^2)):
    let g:=Matrix.diagonal (diagMetric Q M ζ)
    let gInv:=Matrix.diagonal (fun i=>(diagMetric Q M ζ i)⁻¹)
    sqrt g.det*gInv 1 1=radiusWeight Q M (ζ^2)/ζ^3 ∧
    sqrt g.det*gInv 0 0=clockWeight Q M (ζ^2)/ζ^3:=by
  dsimp only
  rw [Matrix.det_diagonal]
  unfold diagMetric
  simp [Fin.prod_univ_succ,Matrix.diagonal]
  have P:0<Utime Q M (ζ^2)*(Uspace Q M (ζ^2))^3*Urad Q M (ζ^2):=by positivity
  have E:Utime Q M (ζ^2)/ζ^2*(Urad Q M (ζ^2)/ζ^2)*
       (Uspace Q M (ζ^2)/ζ^2)^3=Utime Q M (ζ^2)*(Uspace Q M (ζ^2))^3*Urad Q M (ζ^2)/ζ^10:=by
    field_simp [zp.ne'] <;>ring
  have H:√(Utime Q M (ζ^2)/ζ^2*(Urad Q M (ζ^2)/ζ^2)*
       (Uspace Q M (ζ^2)/ζ^2)^3)=UVvol Q M (ζ^2)/ζ^5:=by
    rw [E,sqrt_div P.le,show ζ^10=(ζ^5)^2 by ring,sqrt_sq (pow_nonneg zp.le 5)]
    rfl
  -- rearrange the actual product before taking its genuine positive square root
  rw [show Utime Q M (ζ^2)/ζ^2*(Urad Q M (ζ^2)/ζ^2*(Uspace Q M (ζ^2)/ζ^2*
      (Uspace Q M (ζ^2)/ζ^2*(Uspace Q M (ζ^2)/ζ^2))))=
        Utime Q M (ζ^2)/ζ^2*(Urad Q M (ζ^2)/ζ^2)*(Uspace Q M (ζ^2)/ζ^2)^3 by ring,H]
  unfold radiusWeight clockWeight
  constructor <;>field_simp [zp.ne',T.ne',R.ne'] <;>ring
#print axioms actual_radial_weight
#print axioms actual_clock_weight
#print axioms actual_kinetic
end AdS5CFT4.Gauge.STUSumRule
