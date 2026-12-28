import AdS5CFT4.Perturbative.GKPLameResolventCubic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual derivative with respect to ell=-e≥0 of the independently
measured finite-period Euclidean action A(ell). The derivative of the
true reciprocal integral is justified by an exact regular difference
quotient; the preceding periodic cubic relation supplies the
nontrivial reduction A′=∫R/(2√C). -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory
open scoped Topology Interval

def lamR(p:Modulus)(ell x:ℝ):ℝ:=euProduct p (-ell) x
def lamA(p:Modulus)(ell:ℝ):ℝ:=euPeriodAction p (-ell)
def lamI(p:Modulus)(ell:ℝ):ℝ:=euIntegral p (-ell) (euFullPeriod p)

theorem lamR_pos(p:Modulus){ell:ℝ}(L:0≤ell)(x:ℝ):0<lamR p ell x:=euProduct_pos p (neg_nonpos.mpr L) x
theorem lamR_cont(p:Modulus)(ell:ℝ):Continuous (lamR p ell):=euProduct_cont p (-ell)

theorem lamRate_jet(p:Modulus){ell:ℝ}(L:0≤ell):
    HasDerivAt (fun t=>euRate p (-t)) (euPairSum p (-ell)/(2*euRate p (-ell))) ell:=by
  have H:HasDerivAt (fun t:ℝ=>euCubic p (-t)) (euPairSum p (-ell)) ell:=by
    have A:HasDerivAt (fun t:ℝ=>p.k^2+t) 1 ell:=(hasDerivAt_id ell).const_add _
    have B:HasDerivAt (fun t:ℝ=>1+t) 1 ell:=(hasDerivAt_id ell).const_add _
    have C:HasDerivAt (fun t:ℝ=>1+p.k^2+t) 1 ell:=(hasDerivAt_id ell).const_add _
    convert (A.mul B).mul C using 1
    · funext z;unfold euCubic;simp only [Pi.mul_apply];ring
    · unfold euPairSum;simp only [Pi.mul_apply];ring
  exact H.sqrt (euCubic_pos p (neg_nonpos.mpr L)).ne'

theorem lamI_difference(p:Modulus){ell h:ℝ}(L:0≤ell)(H:ell<h):
    (lamI p h-lamI p ell)/(h-ell)=
      ∫x in (0:ℝ)..euFullPeriod p,-(lamR p h x*lamR p ell x)⁻¹:=by
  have A:=euInv_cont p (e:=-h) (by linarith)
  have B:=euInv_cont p (e:=-ell) (by linarith)
  unfold lamI euIntegral
  rw [←intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    ←intervalIntegral.integral_div]
  congr 1
  funext x
  change ((lamR p h x)⁻¹-(lamR p ell x)⁻¹)/(h-ell)=_
  have X:=lamR_pos p (show 0≤h by linarith) x
  have Y:=lamR_pos p L x
  field_simp [X.ne',Y.ne',(sub_pos.mpr H).ne']
  unfold lamR euProduct
  ring

theorem lamI_right_jet(p:Modulus){ell:ℝ}(L:0≤ell):
    HasDerivWithinAt (lamI p) (-(∫x in (0:ℝ)..euFullPeriod p,(lamR p ell x^2)⁻¹)) (Ioi ell) ell:=by
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl ell)).mpr
  let F:=fun h:ℝ=>∫x in (0:ℝ)..euFullPeriod p,-(lamR p (max h 0) x*lamR p ell x)⁻¹
  have R:Continuous (fun z:ℝ×ℝ=>lamR p (max z.1 0) z.2):=by
    have A:Continuous (fun z:ℝ×ℝ=>euProduct p 0 z.2):=(euProduct_cont p 0).comp continuous_snd
    have B:Continuous (fun z:ℝ×ℝ=>max z.1 0):=continuous_fst.max continuous_const
    have H:(fun z:ℝ×ℝ=>lamR p (max z.1 0) z.2)=fun z=>euProduct p 0 z.2+max z.1 0:=by
      funext z;unfold lamR euProduct;ring
    rw [H]
    exact A.add B
  have A:Continuous (fun z:ℝ×ℝ=> -(lamR p (max z.1 0) z.2*lamR p ell z.2)⁻¹):=
    ((R.mul ((lamR_cont p ell).comp continuous_snd)).inv₀
      (fun z=>mul_ne_zero (lamR_pos p (le_max_right _ _) _).ne' (lamR_pos p L _).ne')).neg
  have B:Continuous F:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' A _ _
  have C:F ell=-(∫x in (0:ℝ)..euFullPeriod p,(lamR p ell x^2)⁻¹):=by
    unfold F
    rw [max_eq_left L,←intervalIntegral.integral_neg]
    simp only [pow_two]
  have T:=((B.tendsto ell).mono_left (nhdsWithin_le_nhds:𝓝[>] ell≤𝓝 ell))
  rw [C] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi ell)] with h H
  unfold F
  rw [max_eq_left (show 0≤h by linarith [show ell<h from H]),slope_def_field]
  exact (lamI_difference p L H).symm

private theorem moment_algebra (a b c i j r:ℝ)(N:a≠0)(C:a^2=c)(M:r=b*i-2*c*j):
    r/(2*a)=b/(2*a)*i+a*(-j):=by
  rw [M,←C]
  field_simp [N] <;>ring

theorem actual_lamAction_right_jet(p:Modulus){ell:ℝ}(L:0≤ell):
    HasDerivWithinAt (lamA p) ((∫x in (0:ℝ)..euFullPeriod p,lamR p ell x)/(2*euRate p (-ell))) (Ioi ell) ell:=by
  have A:=(lamRate_jet p L).hasDerivWithinAt (s:=Ioi ell)
  have B:=lamI_right_jet p L
  have E:=A.mul B
  have M:=euPeriodic_moment_relation p (neg_nonpos.mpr L)
  have C:=euRate_sq p (neg_nonpos.mpr L)
  have N:euRate p (-ell)≠0:=(euRate_pos p (neg_nonpos.mpr L)).ne'
  unfold lamA euPeriodAction
  change HasDerivWithinAt (fun t=>euRate p (-t)*lamI p t) _ _ _
  convert E using 1
  exact moment_algebra (euRate p (-ell)) (euPairSum p (-ell)) (euCubic p (-ell))
    (∫x in (0:ℝ)..euFullPeriod p,(euProduct p (-ell) x)⁻¹)
    (∫x in (0:ℝ)..euFullPeriod p,((euProduct p (-ell) x)^2)⁻¹)
    (∫x in (0:ℝ)..euFullPeriod p,euProduct p (-ell) x) N C M

#print axioms lamI_right_jet
#print axioms actual_lamAction_right_jet
end AdS5CFT4.Perturbative.GKP.Lame
