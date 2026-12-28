import AdS5CFT4.Gauge.KIScalarPotential
/-! Actual logarithmic-radial integrating factor of the n=3
scalar gravitational master. u=1/r increases towards the
horizon, so d/dr_*=-black ∂_u. The normalized field ψ is
H Φ/√u (not the master Φ itself). Derive its actual static
row and positive canonical pair; no assumption of positivity
of the original scalar potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIScalar
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral (black bpos)
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (df)
open AdS5CFT4.Gauge.MaxwellStatic (black_jet)
open AdS5CFT4.Gauge.MaxwellStatic.General
def lift(m u:ℝ):ℝ:=Real.sqrt u/H m u
def weight(m u:ℝ):ℝ:=u/H m u^2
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
theorem actual_weight_jet {m u:ℝ}(hm:0<m):
    HasDerivAt (weight m) ((H m u-24*u^2)/H m u^3) u:=by
  apply ((hasDerivAt_id' u).div ((H_jet m u).pow 2) (pow_ne_zero _ (H_pos hm).ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(H_pos (u:=u) hm).ne'];ring
theorem weight_log_derivative {m u:ℝ}(hm:0<m)(hu:0<u):
    HasDerivAt (weight m) (2*g m u*weight m u) u:=by
  apply (actual_weight_jet (u:=u) hm).congr_deriv
  unfold g weight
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
theorem weight_pos {m u:ℝ}(hm:0<m)(hu:0<u):0<weight m u:=div_pos hu (sq_pos_of_pos (H_pos hm))
theorem actual_canonical {m:ℝ}(hm:0<m){q:ℂ}{U DU:ℝ→ℂ}(E:Original m q U DU):
    AdS5CFT4.Gauge.MaxwellStatic.General.Solves (aWeight m) (bWeight m) (cWeight m) q (canon m U DU):=by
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
#print axioms actual_original_jets
#print axioms actual_intertwiner
#print axioms actual_canonical
end AdS5CFT4.Gauge.KIScalar
