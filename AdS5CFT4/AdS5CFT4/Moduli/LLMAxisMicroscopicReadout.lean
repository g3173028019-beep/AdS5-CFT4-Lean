import AdS5CFT4.Moduli.LLMAxisGammaProduct
import AdS5CFT4.Moduli.LLMAxisGammaVariance
/-! Actual original axis LLM Poisson readout, at finite-N height
y=c/√N. This is the axis specialization of the literal prior
empiricalZ formula; the old displacement-geometry closure is not
needed. The variance is that of the original Slater measurement. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real Finset MeasureTheory
open scoped BigOperators

def exactAxisProbe(N:ℕ)(y:ℝ)(z:ℂ):ℝ:=
 π*K y (0-(sqrt (N:ℝ))⁻¹ • z)

def axisEmpirical(N:ℕ)(y:ℝ)(x:Fin N→ℂ):ℂ:=
 affine (1/2) (-((1/(N:ℝ):ℝ):ℂ)) (stat (realTest (exactAxisProbe N y))) x

theorem microscopic_axis_probe {N:ℕ}(Np:0<N){c:ℝ}(cp:0<c)(z:ℂ):
 exactAxisProbe N (c/sqrt (N:ℝ)) z=(N:ℝ)*axisRadial c (‖z‖^2):=by
 have D:0<(N:ℝ):=by exact_mod_cast Np
 have S:0<sqrt (N:ℝ):=sqrt_pos.mpr D
 rw [axis_radial_eq c (sq_nonneg _)]
 unfold exactAxisProbe microscopicKernel K rad
 rw [zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr S.le)]
 rw [mul_pow,inv_pow,div_pow,Real.sq_sqrt D.le]
 have H:‖z‖^2+c^2≠0:=by positivity
 field_simp [D.ne',Real.pi_ne_zero,H]
 <;>ring

theorem actual_axis_eq {N:ℕ}(Np:0<N){c:ℝ}(cp:0<c):
 axisEmpirical N (c/sqrt (N:ℝ))=
  affine (1/2) (-1) (stat (radialReal (axisRadial c))) :=by
 funext x
 have E(z:ℂ):realTest (exactAxisProbe N (c/sqrt (N:ℝ))) z=
   (N:ℂ)*radialReal (axisRadial c) z:=by
  rw [realTest,microscopic_axis_probe Np cp]
  unfold radialReal radialTest
  push_cast
  rfl
 unfold axisEmpirical affine stat
 simp_rw [E,←mul_sum]
 push_cast
 have D:(N:ℂ)≠0:=by exact_mod_cast Np.ne'
 field_simp [D] <;>ring

lemma axis_admissible {N:ℕ}(u:Fin N→ℕ){c:ℝ}(cp:0<c):
 admissible u (radialReal (axisRadial c)):=by
 rw [radial_real_eq]
 apply realTest_good u _ ((axis_cont cp).comp (continuous_norm.pow 2))
 intro z
 exact axis_bound cp _

lemma axis_square_admissible {N:ℕ}(u:Fin N→ℕ){c:ℝ}(cp:0<c):
 admissible u (radialReal (fun s=>axisRadial c s^2)):=by
 rw [radial_real_eq]
 apply realTest_good u _ (((axis_cont cp).comp (continuous_norm.pow 2)).pow 2)
 intro z
 change |axisRadial c (‖z‖^2)^2|≤(1/c^2)^2
 rw [abs_of_nonneg (sq_nonneg _),←sq_abs (axisRadial c (‖z‖^2))]
 exact pow_le_pow_left₀ (abs_nonneg _) (axis_bound cp _) 2

theorem actual_microscopic_variance {n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){c:ℝ}(cp:0<c):
 (variance u (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re=
  ∑i:Fin (n+2),gammaVariance (u i) c:=by
 rw [actual_axis_eq (by omega) cp]
 have F:=axis_admissible u cp
 have E:prodTest (radialReal (axisRadial c)) (radialReal (axisRadial c))=
    radialReal (fun s=>axisRadial c s^2):=by
  funext z
  simp [prodTest,radialReal,radialTest,pow_two]
 have FF:admissible u (prodTest (radialReal (axisRadial c)) (radialReal (axisRadial c))):=by
  rw [E];exact axis_square_admissible u cp
 have V:variance u (affine (1/2) (-1) (stat (radialReal (axisRadial c))))=
    variance u (stat (radialReal (axisRadial c))) :=by
  rw [affine_variance hu (actual_stat_int F) (actual_product_int F F FF)]
  ring
 rw [V]
 have Q:=actual_radial_variance hu (axisRadial c) F (axis_square_admissible u cp)
 rw [Q,Complex.re_sum]
 apply sum_congr rfl
 intro i _
 simp [gammaVariance,pow_two,Complex.mul_re]

theorem actual_microscopic_lower {n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){c:ℝ}(cp:0<c)
 (i:Fin (n+2))(hi:u i=0):
  0<gammaVariance 0 c ∧ gammaVariance 0 c≤
   (variance u (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re:=by
 refine ⟨gamma_variance_positive 0 cp,?_⟩
 rw [actual_microscopic_variance hu cp,←hi]
 exact single_le_sum (fun j _=>gamma_variance_nonneg (u j) cp) (mem_univ i)

theorem actual_vacuum_lower(n:ℕ){c:ℝ}(cp:0<c):
 0<gammaVariance 0 c ∧ gammaVariance 0 c≤
 (variance (fun i:Fin (n+2)=>i.val) (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re:=
 actual_microscopic_lower Fin.val_injective cp 0 rfl

theorem actual_staircase_lower(n:ℕ){c:ℝ}(cp:0<c):
 0<gammaVariance 0 c ∧ gammaVariance 0 c≤
 (variance (fun i:Fin (n+2)=>2*i.val) (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re:=
 actual_microscopic_lower (fun i j h=>Fin.ext (by omega)) cp 0 rfl

#print axioms microscopic_axis_probe
#print axioms actual_microscopic_variance
#print axioms actual_vacuum_lower
#print axioms actual_staircase_lower
end AdS5CFT4.Moduli.LLM.Probe
