import AdS5CFT4.Moduli.D3ShellIsraelJump
import AdS5CFT4.Moduli.D3ProbeQuartic
/-! Independently vary the literal static D3 worldvolume determinant
and its measured uniform angular smearing. The source's comoving
number measure is fixed under metric variations: angular stress
cannot be manufactured by differentiating a metric-dependent
physical charge *density* while holding that density fixed. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix Finset MeasureTheory
open AdS5CFT4.Moduli.Probe4 (tension3)
open scoped Matrix BigOperators

abbrev WorldMat:=Matrix (Fin 4) (Fin 4) ℝ
abbrev AngularMat:=Matrix (Fin 5) (Fin 5) ℝ

def angularRadius(H R:ℝ):ℝ:=sqrt (sqrt H)*R
def angularArea(H R:ℝ):ℝ:=∫ _:FiveSphere,angularRadius H R^5 ∂sphereMeasure

theorem actual_angular_density {H R:ℝ}(hp:0<H)(rp:0<R):
    sqrt ((sphere H R • (1:AngularMat)).det)=angularRadius H R^5:=by
  have E:sphere H R=(angularRadius H R)^2:=by
    unfold sphere angularRadius
    rw [mul_pow,sq_sqrt (sqrt_nonneg _)]
  rw [E,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,←pow_mul,
    show 2*5=5*2 by norm_num,pow_mul,sqrt_sq (by unfold angularRadius;positivity)]
theorem measured_angularArea(H R:ℝ):angularArea H R=Real.pi^3*angularRadius H R^5:=by
  simp [angularArea,integral_const,fiveSphere_area,smul_eq_mul]

def varyWorld(H:ℝ)(b:Ix→ℝ)(ε:ℝ):WorldMat:=
  diagonal (fun i=>sign i*parallel H*(1+ε*b (.inl i)))
def dbi(T H:ℝ)(b:Ix→ℝ)(ε:ℝ):ℝ:= -T*sqrt (-(varyWorld H b ε).det)
def weights(b:Ix→ℝ)(ε:ℝ):ℝ:=∏i:Fin 4,(1+ε*b (.inl i))

theorem actual_dbi_det(H:ℝ)(b:Ix→ℝ)(ε:ℝ):
    -(varyWorld H b ε).det=(parallel H)^4*weights b ε:=by
  rw [varyWorld,Matrix.det_diagonal,weights]
  simp [Fin.prod_univ_succ,sign]
  ring

theorem weight_jet(b:Ix→ℝ):HasDerivAt (weights b) (∑i:Fin 4,b (.inl i)) 0:=by
  have J(i:Fin 4):HasDerivAt (fun ε:ℝ=>1+ε*b (.inl i)) (b (.inl i)) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (b (.inl i))).const_add 1
  have P:=(((J 0).fun_mul (J 1)).fun_mul (J 2)).fun_mul (J 3)
  convert P using 1
  · funext ε
    simp [weights,Fin.prod_univ_succ]
    ring
  · simp [Fin.sum_univ_four]

theorem density_at_zero {H:ℝ}(hp:0<H)(b:Ix→ℝ):
    sqrt (-(varyWorld H b 0).det)=(parallel H)^2:=by
  rw [actual_dbi_det,show weights b 0=1 by simp [weights],mul_one,
    show (parallel H)^4=((parallel H)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem dbi_jet {H:ℝ}(hp:0<H)(T:ℝ)(b:Ix→ℝ):
    HasDerivAt (dbi T H b) (-T*(parallel H)^2/2*(∑i:Fin 4,b (.inl i))) 0:=by
  have p:0<parallel H:=by unfold parallel;positivity
  have J:HasDerivAt (fun ε=> -(varyWorld H b ε).det)
      ((parallel H)^4*(∑i:Fin 4,b (.inl i))) 0:=by
    convert (weight_jet b).const_mul ((parallel H)^4) using 1
    funext ε;rw [actual_dbi_det]
  have he:-(varyWorld H b 0).det≠0:=by rw [actual_dbi_det];simp [weights,p.ne']
  have F:HasDerivAt (dbi T H b) (-T*((parallel H)^4*(∑i:Fin 4,b (.inl i))/
      (2*sqrt (-(varyWorld H b 0).det)))) 0:=(J.sqrt he).const_mul (-T)
  apply F.congr_deriv
  rw [density_at_zero hp b]
  field_simp [p.ne'] <;>ring

def sourceStress(T H R:ℝ)(N:ℕ):Mat:=(-N*T/angularArea H R) • parallelProjection
def shellDensity(H R:ℝ):ℝ:=(parallel H)^2*angularRadius H R^5
def smearAction(T H:ℝ)(N:ℕ)(b:Ix→ℝ)(ε:ℝ):ℝ:=
  ∫ _:FiveSphere,(N:ℝ)/Real.pi^3*dbi T H b ε ∂sphereMeasure

theorem actual_smear_action(T H:ℝ)(N:ℕ)(b:Ix→ℝ)(ε:ℝ):
    smearAction T H N b ε=N*dbi T H b ε:=by
  rw [smearAction,integral_const,fiveSphere_area,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem measured_stress_pair {H R:ℝ}(hp:0<H)(rp:0<R)(T:ℝ)(N:ℕ)(b:Ix→ℝ):
    HasDerivAt (smearAction T H N b)
      (Real.pi^3*shellDensity H R/2*(∑i:Ix,sourceStress T H R N i i*b i)) 0:=by
  have J:HasDerivAt (smearAction T H N b) ((N:ℝ)*(-T*(parallel H)^2/2*
      (∑i:Fin 4,b (.inl i)))) 0:=by
    convert (dbi_jet hp T b).const_mul (N:ℝ) using 1
    funext ε;rw [actual_smear_action]
  apply J.congr_deriv
  have a:0<angularRadius H R:=by unfold angularRadius;positivity
  simp [sourceStress,parallelProjection,Fintype.sum_sum_type,Matrix.smul_apply,shellDensity,measured_angularArea,
    ←Finset.mul_sum]
  field_simp [a.ne',Real.pi_ne_zero]

#print axioms actual_angular_density
#print axioms actual_dbi_det
#print axioms dbi_jet
#print axioms measured_stress_pair
end AdS5CFT4.Moduli.UniformShell.Israel
