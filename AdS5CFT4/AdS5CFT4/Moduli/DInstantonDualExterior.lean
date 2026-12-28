import AdS5CFT4.Moduli.DInstantonDualDivergence
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
/-! Actual dual-equation form components in the conformal ten-chart.
Coordinate nine-form coefficients are obtained by multiplying each
orthonormal covector by 1/√s, then the true top exterior derivative is
the alternating omitted-index sum. The weighted dual one-form is
literally −dH⁻¹ and its exterior derivative is zero by the library's
actual d²=0 theorem on the source-free smooth patch. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Filter Set Finset ContinuousAlternatingMap
open scoped BigOperators Topology
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS AdS5CFT4.Localization.DInstantonFluxJet

def coordinateNine(a:X)(g c:ℝ)(j:J)(x:X):ℝ:=actualNine a g c x (missing9 j)/(sqrt (s x))^9

theorem true_Nine_coordinate {a x:X}{g c:ℝ}(S:0<s x)(j:J):
    coordinateNine a g c j x=eps j*dualCurrent a g c (frameEquiv.symm j) x:=by
  have sp:0<sqrt (s x):=sqrt_pos.mpr S
  rw [coordinateNine,actualNine,star1_omit,dualCurrent,current_formula S.ne']
  simp only [dualVector,Hfield,frameGrad]
  have h:s x^4=(sqrt (s x))^8:=by rw [show (8:ℕ)=2*4 by decide,pow_mul,sq_sqrt S.le]
  rw [h]
  field_simp [sp.ne']
  <;>ring

/-- A 10-form has only its oriented top component. The exterior
coefficient of this actual 9-form is the usual alternating derivative. -/
def exteriorTop(a:X)(g c:ℝ)(x:X):ℝ:=∑j,eps j*derivative (frameEquiv.symm j) (coordinateNine a g c j) x

theorem actual_F9_Bianchi {a x:X}{g c:ℝ}(S:0<s x)(Q:q a x≠0):exteriorTop a g c x=0:=by
  have comp(j:J):derivative (frameEquiv.symm j) (coordinateNine a g c j) x=eps j*derivative (frameEquiv.symm j) (dualCurrent a g c (frameEquiv.symm j)) x:=by
    let i:=frameEquiv.symm j
    have ev:(fun t=>coordinateNine a g c j (line x i t))=ᶠ[𝓝 0]
        (fun t=>eps j*dualCurrent a g c i (line x i t)):=by
      have ss:∀ᶠt in 𝓝 (0:ℝ),0<s (line x i t):=(s_D x i).continuousAt.eventually_const_lt (by simpa using S)
      filter_upwards [ss] with t ht
      exact true_Nine_coordinate ht j
    have h:HasDerivAt (fun t=>dualCurrent a g c i (line x i t)) (derivative i (dualCurrent a g c i) x) 0:=by
      unfold dualCurrent derivative
      exact ((actual_H_current_jet (g:=g) (c:=c) S.ne' Q i).neg).differentiableAt.hasDerivAt
    unfold derivative
    rw [ev.deriv_eq,(h.const_mul (eps j)).deriv]
    rfl
  unfold exteriorTop
  simp_rw [comp,←mul_assoc,←pow_two,eps_squared,one_mul]
  rw [←Equiv.sum_comp frameEquiv (fun j=>derivative (frameEquiv.symm j) (dualCurrent a g c (frameEquiv.symm j)) x)]
  simpa only [Equiv.symm_apply_apply] using dual_current_closed (a:=a) (g:=g) (c:=c) S Q

def scalarPrimitive(a:X)(g c:ℝ)(x:X):ℝ:= -(field a g c x)⁻¹

theorem field_C2 {a x:X}{g c:ℝ}(Q:q a x≠0):ContDiffAt ℝ 2 (field a g c) x:=by
  have hs:ContDiff ℝ 2 s:=by unfold s form;fun_prop
  have hq:ContDiff ℝ 2 (q a):=by unfold q form;fun_prop
  unfold field green f
  exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul ((hs.contDiffAt.pow 2).div (hq.contDiffAt.pow 4) (pow_ne_zero 4 Q))))

theorem primitive_C2 {a x:X}{g c:ℝ}(G:0<g)(C:0≤c)(Q:q a x≠0):ContDiffAt ℝ 2 (scalarPrimitive a g c) x:=by
  unfold scalarPrimitive
  exact ((field_C2 Q).inv (AdS5CFT4.Localization.DInstantonBPS.positive G C).ne').neg

def primitiveZero(a:X)(g c:ℝ)(x:X):X [⋀^Fin 0]→L[ℝ] ℝ:=constOfIsEmpty ℝ X (Fin 0) (scalarPrimitive a g c x)
def weightedDualOne(a:X)(g c:ℝ)(x:X):X [⋀^Fin 1]→L[ℝ] ℝ:=extDeriv (primitiveZero a g c) x

theorem actual_weighted_dual_closed {a x:X}{g c:ℝ}(G:0<g)(C:0≤c)(Q:q a x≠0):
    extDeriv (weightedDualOne a g c) x=0:=by
  have h:ContDiffAt ℝ 2 (primitiveZero a g c) x:=by
    change ContDiffAt ℝ 2 (fun x=>(constOfIsEmptyLIE ℝ X ℝ (Fin 0)) (scalarPrimitive a g c x)) x
    exact (constOfIsEmptyLIE ℝ X ℝ (Fin 0)).toContinuousLinearMap.contDiff.contDiffAt.comp x (primitive_C2 G C Q)
  exact extDeriv_extDeriv_apply h (by simp)

theorem true_line_jet(x:X)(i:I):HasDerivAt (fun t=>line x i t) (Pi.single i 1) 0:=by
  have e:(fun t:ℝ=>line x i t)=fun t=>x+t•Pi.single i (1:ℝ):=by
    funext t j
    by_cases h:j=i <;>simp [line,h,Pi.single_apply,eq_comm]
  rw [e]
  simpa using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add x)

theorem actual_dual_one_component {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0)(i:I):
    weightedDualOne a g c x (fun _=>Pi.single i 1)=
      exp (-2*phi a g c x)*star9 (actualNine a g c x) (frameEquiv i)/sqrt (s x):=by
  have hp:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have h:field a g c (line x i 0)≠0:=by simpa using hp.ne'
  have d:=((actual_H_jet Q i).inv h).neg
  have d':HasDerivAt (fun t=>scalarPrimitive a g c (line x i t)) (derivative i (field a g c) x/(field a g c x)^2) 0:=by
    apply d.congr_deriv
    simp only [line0]
    ring
  have dd:derivative i (field a g c) x/(field a g c x)^2=fderiv ℝ (scalarPrimitive a g c) x (Pi.single i 1):=
    d'.unique (((primitive_C2 G C Q).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (true_line_jet x i) (line0 x i).symm)
  unfold weightedDualOne primitiveZero
  rw [extDeriv_constOfIsEmpty]
  change fderiv ℝ (scalarPrimitive a g c) x (Pi.single i 1)=_
  rw [←dd,actualNine,(star_squared (dualVector a g c x) (star1 (dualVector a g c x))).1]
  simp only [dualVector,Hfield,frameGrad,Equiv.symm_apply_apply,neg_neg]
  rw [phi,show -2*log (field a g c x)=-(log (field a g c x)+log (field a g c x)) by ring,exp_neg,exp_add,exp_log hp]
  field_simp [(sqrt_pos.mpr S).ne',hp.ne']
  <;>ring
#print axioms actual_F9_Bianchi
#print axioms actual_weighted_dual_closed
#print axioms actual_dual_one_component
end AdS5CFT4.Moduli.IIB.DualInstanton
