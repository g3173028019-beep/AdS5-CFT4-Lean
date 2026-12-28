import AdS5CFT4.Gauge.KIScalarAllWork
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Original KI mode and true first canonical transformation
extracted from the checked historical KIScalarCanonical.
NEW: exact generalized ground-state canonical map using
v=1+(m/4)u² and the all-momentum positive remainder. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real Complex Filter Set
open scoped Topology ComplexConjugate
open General
def lift(m u:ℝ):ℝ:=Real.sqrt u/H m u
theorem lift_pos {m u:ℝ}(hm:0<m)(hu:0<u):0<lift m u:=
  div_pos (Real.sqrt_pos.mpr hu) (H_pos hm)
theorem lift_jet {m u:ℝ}(hm:0<m)(hu:0<u):
    HasDerivAt (lift m) (lift m u*g m u) u:=by
  apply ((Real.hasDerivAt_sqrt hu.ne').div (H_jet m u) (H_pos (u:=u) hm).ne').congr_deriv
  unfold lift g
  have R:Real.sqrt u≠0:=(Real.sqrt_pos.mpr hu).ne'
  field_simp [R,(H_pos (u:=u) hm).ne',hu.ne']
  rw [Real.sq_sqrt hu.le];ring
theorem lift_djet {m u:ℝ}(hm:0<m)(hu:0<u):
    HasDerivAt (fun t=>lift m t*g m t) (lift m u*(g m u^2+dg m u)) u:=by
  apply ((lift_jet hm hu).fun_mul (g_jet hm hu)).congr_deriv
  ring
theorem weight_log_derivative {m u:ℝ}(hm:0<m)(hu:0<u):
    HasDerivAt (weight m) (2*g m u*weight m u) u:=by
  apply (weight_jet (u:=u) hm).congr_deriv
  unfold dw g weight
  field_simp [(H_pos (u:=u) hm).ne',hu.ne'];ring
def originalRow(m:ℝ)(q:ℂ)(u:ℝ)(A D DD:ℂ):ℂ:=
  (black u^2:ℝ)*DD+(black u*df u:ℝ)*D-(q^2+potential m u)*A
def transformedRow(m:ℝ)(q:ℂ)(u:ℝ)(A D DD:ℂ):ℂ:=
  (black u^2:ℝ)*DD+(black u*df u+2*black u^2*g m u:ℝ)*D-(q^2+eff m u)*A
theorem actual_intertwiner {m:ℝ}(hm:0<m)(q:ℂ){u:ℝ}(hu:0<u)(A D DD:ℂ):
    originalRow m q u ((lift m u:ℝ)*A)
      ((lift m u:ℝ)*(D+(g m u:ℝ)*A))
      ((lift m u:ℝ)*(DD+2*(g m u:ℝ)*D+(g m u^2+dg m u:ℝ)*A))=
    (lift m u:ℝ)*transformedRow m q u A D DD:=by
  have E:=true_S_deformation hm hu
  unfold Sd S at E
  have C:((potential m u-black u*(df u*g m u+black u*dg m u)-(black u*g m u)^2:ℝ):ℂ)=eff m u:=by exact_mod_cast E
  unfold originalRow transformedRow
  push_cast at *
  linear_combination -(lift m u:ℂ)*A*C
def originalField(m:ℝ)(U:ℝ→ℂ)(u:ℝ):ℂ:=(lift m u:ℝ)*U u
theorem actual_original_jets {m u:ℝ}(hm:0<m)(hu:0<u){U DU:ℝ→ℂ}{DD:ℂ}
    (D:HasDerivAt U (DU u) u)(E:HasDerivAt DU DD u):
    HasDerivAt (originalField m U) ((lift m u:ℝ)*(DU u+(g m u:ℝ)*U u)) u∧
    HasDerivAt (fun t=> (lift m t:ℝ)*(DU t+(g m t:ℝ)*U t))
      ((lift m u:ℝ)*(DD+2*(g m u:ℝ)*DU u+(g m u^2+dg m u:ℝ)*U u)) u:=by
  refine ⟨?_,?_⟩
  · apply ((lift_jet hm hu).ofReal_comp.fun_mul D).congr_deriv
    push_cast;ring
  · have P:=E.add (((g_jet hm hu).ofReal_comp).fun_mul D)
    apply ((lift_jet hm hu).ofReal_comp.fun_mul P).congr_deriv
    simp only [Pi.add_apply]
    push_cast;ring
def Original(m:ℝ)(q:ℂ)(U DU:ℝ→ℂ):Prop:=
  ∀u∈exterior, HasDerivAt U (DU u) u∧DifferentiableAt ℝ DU u∧
    originalRow m q u (originalField m U u) ((lift m u:ℝ)*(DU u+(g m u:ℝ)*U u))
      ((lift m u:ℝ)*(deriv DU u+2*(g m u:ℝ)*DU u+(g m u^2+dg m u:ℝ)*U u))=0
def aWeight(m u:ℝ):ℝ:=1/(black u*weight m u)
def bWeight(m u:ℝ):ℝ:=weight m u/black u
def cWeight(m u:ℝ):ℝ:=bWeight m u*eff m u
def canon(m:ℝ)(U DU:ℝ→ℂ)(u:ℝ):UP:=(U u,(black u*weight m u:ℝ)*DU u)
theorem actual_canonical {m:ℝ}(hm:0<m){q:ℂ}{U DU:ℝ→ℂ}(E:Original m q U DU):
    General.Solves (aWeight m) (bWeight m) (cWeight m) q (canon m U DU):=by
  intro u hu
  obtain ⟨D,F,R⟩:=E u hu
  have A:=actual_intertwiner hm q hu.1 (U u) (DU u) (deriv DU u)
  unfold originalField at R
  rw [R] at A
  have O:transformedRow m q u (U u) (DU u) (deriv DU u)=0:=
    (mul_eq_zero.mp A.symm).resolve_left (ofReal_ne_zero.mpr (lift_pos hm hu.1).ne')
  have B:=bpos ⟨hu.1.le,hu.2⟩
  have W:=weight_pos hm hu.1
  have Uj:HasDerivAt U ((aWeight m u:ℝ)*(canon m U DU u).2) u:=by
    apply D.congr_deriv
    unfold aWeight canon
    push_cast;field_simp [ofReal_ne_zero.mpr B.ne',ofReal_ne_zero.mpr W.ne']
  have Jj:HasDerivAt (fun t=>(black t*weight m t:ℝ)*DU t)
      (((bWeight m u:ℝ)*q^2+(cWeight m u:ℝ))*U u) u:=by
    apply (((black_jet u).fun_mul (weight_log_derivative hm hu.1)).ofReal_comp.fun_mul F.hasDerivAt).congr_deriv
    simp only [cWeight,bWeight,transformedRow] at *
    push_cast at *
    field_simp [ofReal_ne_zero.mpr B.ne']
    linear_combination O
  exact Uj.prodMk Jj
def transform(m:ℝ)(W:UP)(u:ℝ):UP:=
  (W.1/(v m u:ℂ),(v m u:ℂ)*W.2-(pv m u:ℂ)*W.1)
theorem transform_actual {m:ℝ}(hm:0<m){q:ℂ}{W:ℝ→UP}
    (D:Solves (aWeight m) (bWeight m) (cWeight m) q W):
    Solves (fun u=>1/pn m u) (bn m) (cn m) q (fun u=>transform m (W u) u):=by
  intro u hu
  have V:=(D u hu).hasFDerivAt
  have A:HasDerivAt (fun u=>(W u).1) ((aWeight m u:ℂ)*(W u).2) u:=by
    simpa [row] using V.fst.hasDerivAt
  have B:HasDerivAt (fun u=>(W u).2) (((bWeight m u:ℂ)*q^2+(cWeight m u:ℂ))*(W u).1) u:=by
    simpa [row] using V.snd.hasDerivAt
  have Nv:(v m u:ℂ)≠0:=ofReal_ne_zero.mpr (v_pos hm u).ne'
  have Np:(p m u:ℂ)≠0:=ofReal_ne_zero.mpr (p_pos hm hu).ne'
  have Nh:(H m u:ℂ)≠0:=ofReal_ne_zero.mpr (H_pos hm).ne'
  have Nb:(black u:ℂ)≠0:=ofReal_ne_zero.mpr (bpos ⟨hu.1.le,hu.2⟩).ne'
  have Nw:(weight m u:ℂ)≠0:=ofReal_ne_zero.mpr (weight_pos hm hu.1).ne'
  have C:=A.div (v_jet m u).ofReal_comp Nv
  have F:=((v_jet m u).ofReal_comp.fun_mul B).sub ((pv_jet hm).ofReal_comp.fun_mul A)
  have PA:aWeight m u=1/p m u:=rfl
  have BB:bWeight m u=b m u:=rfl
  have CC:cWeight m u=c m u:=by
    unfold cWeight bWeight eff c
    field_simp [(bpos ⟨hu.1.le,hu.2⟩).ne',(H_pos (u:=u) hm).ne']
  unfold row transform
  apply HasDerivAt.prodMk
  · apply C.congr_deriv
    unfold pn pv
    rw [PA]
    push_cast
    field_simp [Nv,Np] <;>ring
  · apply F.congr_deriv
    change (dv m u:ℂ)*(W u).2+(v m u:ℂ)*(((bWeight m u:ℂ)*q^2+(cWeight m u:ℂ))*(W u).1)-
      ((dpv m u:ℂ)*(W u).1+(pv m u:ℂ)*((aWeight m u:ℂ)*(W u).2))=_
    rw [PA,BB,CC]
    unfold bn cn residual pv
    push_cast
    field_simp [Nv,Np] <;>ring
theorem actual_work_change {m u:ℝ}(hm:0<m)(W:UP):
    workC (transform m W u)=workC W-(pv m u/v m u:ℝ)*(absSq W.1:ℂ):=by
  unfold workC transform
  simp only [Prod.fst,Prod.snd]
  rw [map_div₀,conj_ofReal]
  have V:(v m u:ℂ)≠0:=ofReal_ne_zero.mpr (v_pos hm u).ne'
  push_cast
  rw [←conj_sq]
  field_simp [V]
#print axioms actual_canonical
#print axioms transform_actual
#print axioms actual_work_change
end AdS5CFT4.Gauge.KIAll
