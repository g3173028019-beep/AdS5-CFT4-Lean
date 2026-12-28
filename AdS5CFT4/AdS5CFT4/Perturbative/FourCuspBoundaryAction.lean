import AdS5CFT4.Perturbative.FourCuspOriginalEOM
import AdS5CFT4.Perturbative.FourCuspTdualFlux
import Mathlib.MeasureTheory.Integral.Prod

/-! # Boundary action of inverse T-duality, on the physical four-point saddle

The bare original complex Polyakov action is NOT the area of the dual
sheet. At this saddle their difference is an actual radial boundary term
−Δ log z. We evaluate it by FTC on every compact rectangle, so equality
after the indicated boundary transform is not an assertion about actions
with discarded boundaries. Nothing here is a quantum T-duality theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Tdual
open Real Penrose Set Filter MeasureTheory AdS5CFT4.Moduli
open scoped Interval
set_option linter.unusedSimpArgs false

def PU (b u v : ℝ) := Du b u v/D b u v
def PV (b u v : ℝ) := Dv b u v/D b u v
def HU (b u v : ℝ) := (D b u v^2-Du b u v^2)/D b u v^2
def HV (b u v : ℝ) := (D b u v^2-Dv b u v^2)/D b u v^2
def original (a b u v : ℝ) := ((deriv (fun t=>z a b t v) u)^2+(deriv (fun t=>z a b u t) v)^2-
  minkowski4 (chU a b u v) (chU a b u v)-minkowski4 (chV a b u v) (chV a b u v))/(2*z a b u v^2)

theorem log_normal {a b : ℝ} (A : 0<a) (B : |b|<1) (u v : ℝ) :
    deriv (fun s=>log (z a b s v)) u=PU b u v ∧ deriv (fun s=>log (z a b u s)) v=PV b u v:=by
  have Z : z a b u v≠0:=(div_pos (positive B _ _) A).ne'
  have Ju : HasDerivAt (fun s=>z a b s v) (Du b u v/a) u:=by
    simpa only [duform,z,Du] using (hcjet (cosh v) (b*sinh v) u).div_const a
  have Jv : HasDerivAt (fun s=>z a b u s) (Dv b u v/a) v:=by
    simpa only [dvform,z,Dv] using (hcjet (cosh u) (b*sinh u) v).div_const a
  rw [(Ju.log Z).deriv,(Jv.log Z).deriv];simp only [PU,PV,z];constructor <;>field_simp [A.ne',(positive B _ _).ne']

theorem normal_jet {b : ℝ} (B : |b|<1) (u v : ℝ) :
    HasDerivAt (fun s=>PU b s v) (HU b u v) u ∧ HasDerivAt (fun x=>PV b u x) (HV b u v) v:=by
  have J {c k t : ℝ} (P : hc c k t≠0) :
      HasDerivAt (fun x=>(c*sinh x+k*cosh x)/hc c k x)
        ((hc c k t^2-(c*sinh t+k*cosh t)^2)/hc c k t^2) t:=by
    apply (((((hasDerivAt_sinh t).const_mul c).add ((hasDerivAt_cosh t).const_mul k)).div (hcjet c k t) P)).congr_deriv
    simp only [Pi.add_apply,hc];ring
  constructor
  · have P : hc (cosh v) (b*sinh v) u≠0:=by rw [duform];exact (positive B _ _).ne'
    simpa only [duform,PU,Du,HU] using J P
  · have P : hc (cosh u) (b*sinh u) v≠0:=by rw [dvform];exact (positive B _ _).ne'
    simpa only [dvform,PV,Dv,HV] using J P

theorem pointwise_action {a b : ℝ} (A : 0<a) (B : |b|<1) (u v : ℝ) :
    1-original a b u v=HU b u v+HV b u v:=by
  obtain ⟨W,U,_⟩:=actual_gram a b u v;obtain ⟨F,G⟩:=first_integrals b u v
  rw [original,(z_jet _ _ _ _).1,(z_jet _ _ _ _).2,W,U,←F,←G,z,HU,HV]
  field_simp [A.ne',(positive B u v).ne'];ring

theorem continuous_second {b : ℝ} (B : |b|<1) :
    Continuous (fun p : ℝ×ℝ=>HU b p.1 p.2) ∧ Continuous (fun p : ℝ×ℝ=>HV b p.1 p.2):=by
  have N : Continuous (fun p : ℝ×ℝ=>D b p.1 p.2):=by unfold D;fun_prop
  have S : Continuous (fun p : ℝ×ℝ=>Du b p.1 p.2):=by unfold Du;fun_prop
  have T : Continuous (fun p : ℝ×ℝ=>Dv b p.1 p.2):=by unfold Dv;fun_prop
  have nz (p : ℝ×ℝ) : D b p.1 p.2^2≠0:=pow_ne_zero _ (positive B _ _).ne'
  exact ⟨((N.pow 2).sub (S.pow 2)).div (N.pow 2) nz,((N.pow 2).sub (T.pow 2)).div (N.pow 2) nz⟩

theorem rectangleFlux (F G f g : ℝ→ℝ→ℝ) (U : Continuous (fun p : ℝ×ℝ=>f p.1 p.2))
    (V : Continuous (fun p : ℝ×ℝ=>g p.1 p.2)) (DF : ∀x y,HasDerivAt (fun s=>F s y) (f x y) x)
    (DG : ∀x y,HasDerivAt (fun s=>G x s) (g x y) y) (u v s t : ℝ) :
    (∫x in u..v,∫y in s..t,f x y+g x y) =
      (∫y in s..t,F v y-F u y)+(∫x in u..v,G x t-G x s):=by
  have u' (x : ℝ) : Continuous (f x):=U.comp (continuous_const.prodMk continuous_id)
  have v' (x : ℝ) : Continuous (g x):=V.comp (continuous_const.prodMk continuous_id)
  have u'' (y : ℝ) : Continuous (fun x=>f x y):=U.comp (continuous_id.prodMk continuous_const)
  have J (x : ℝ) : (∫y in s..t,f x y+g x y)=(∫y in s..t,f x y)+(∫y in s..t,g x y):=
    intervalIntegral.integral_add ((u' _).intervalIntegrable _ _) ((v' _).intervalIntegrable _ _)
  simp_rw [J]
  have uc:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) U s t
  have vc:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=g) V s t
  rw [intervalIntegral.integral_add (uc.intervalIntegrable _ _) (vc.intervalIntegrable _ _)]
  have swap : (∫x in u..v,∫y in s..t,f x y)=(∫y in s..t,∫x in u..v,f x y):=by
    apply intervalIntegral_intervalIntegral_swap
    apply (U.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  rw [swap];congr 1
  · apply intervalIntegral.integral_congr;intro r _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>DF x r) ((u'' _).intervalIntegrable _ _)
  · apply intervalIntegral.integral_congr;intro r _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>DG r y) ((v' _).intervalIntegrable _ _)

theorem original_boundary_action {a b : ℝ} (A : 0<a) (B : |b|<1) (u v s t : ℝ) :
    (∫x in u..v,∫y in s..t,1-original a b x y) =
      (∫y in s..t,PU b v y-PU b u y)+(∫x in u..v,PV b x t-PV b x s):=by
  simp_rw [pointwise_action A B]
  exact rectangleFlux (PU b) (PV b) (HU b) (HV b) (continuous_second B).1 (continuous_second B).2
    (fun x y=>(normal_jet B x y).1) (fun x y=>(normal_jet B x y).2) u v s t

end AdS5CFT4.Perturbative.FourCusp.Tdual
#print axioms AdS5CFT4.Perturbative.FourCusp.Tdual.original_boundary_action
