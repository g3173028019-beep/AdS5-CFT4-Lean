import AdS5CFT4.Gauge.TwistedIRFlux
/-! Physical external Cartan vector on the actual AdS3×H² product.
Orientation (r,t,x,u,y). The original magnetic F_uy=-La/y² is
held fixed. Actual 5d gauge potential derivatives include both
external radial components and the curved-surface magnetic
component. Hodge calculation uses the already checked true metric,
inverse and determinant, not an inferred three-dimensional norm. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
open Matrix Real
open scoped BigOperators
def A0(L r:ℝ):ℝ:=r/ell L
def U0(_:ℝ):ℝ:=0
def ix(i:Fin 5):Ix:=![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inr 1] i
def gaugePotential(L a:ℝ)(b c:ℝ→ℝ)(r y:ℝ)(i:Ix):ℝ:=match i with
  | .inl i=>if i=1 then b r else if i=2 then c r else 0
  | .inr i=>L*a*omega y i
def rawF(L a:ℝ)(b c:ℝ→ℝ)(r y:ℝ)(i j:Ix):ℝ:=
    pder i (fun r y=>gaugePotential L a b c r y j) r y-
    pder j (fun r y=>gaugePotential L a b c r y i) r y
def field(u v B:ℝ)(i j:Ix):ℝ:=match i,j with
  | .inl i,.inl j=>if i=0∧j=1 then u else if i=1∧j=0 then -u else
      if i=0∧j=2 then v else if i=2∧j=0 then -v else 0
  | .inr i,.inr j=>B*eps i j
  | _,_=>0
theorem actual_field {r y u v:ℝ}{b c:ℝ→ℝ}(hy:0<y)
    (db:HasDerivAt b u r)(dc:HasDerivAt c v r)(L a:ℝ)(i j:Ix):
    rawF L a b c r y i j=field u v (-L*a/y^2) i j:=by
  have D:HasDerivAt (fun t:ℝ=> -(L*a)* (1/t)) (L*a/y^2) y:=by
    apply ((inverse_jet hy).const_mul (-(L*a))).congr_deriv;ring
  have E:HasDerivAt (fun t:ℝ=>L*a*omega t 0) (L*a/y^2) y:=by
    convert D using 1;funext t;simp [omega,neg_div,one_div] <;>ring
  rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
    norm_num [rawF,pder,gaugePotential,field,omega,eps,db.deriv,dc.deriv,E.deriv] <;>ring
def diagInv(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ)(i:Ix):ℝ:=match i with
  | .inl i=>(bdiag (A r) i)⁻¹
  | .inr _=>y^2/area W (U r)
theorem inv_diagonal(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ)(i j:Ix):
    invMetric W A U r y i j=if i=j then diagInv W A U r y i else 0:=by
  rcases i with i|i <;>rcases j with j|j <;>simp [invMetric,hi,diagInv]
def raised(L r y u v B:ℝ)(i j:Ix):ℝ:=∑k:Ix,∑l:Ix,invMetric (areaScale L) (A0 L) U0 r y i k*
    invMetric (areaScale L) (A0 L) U0 r y j l*field u v B k l
theorem actual_raised(L r y u v B:ℝ)(i j:Ix):
    raised L r y u v B i j=invMetric (areaScale L) (A0 L) U0 r y i i*
        invMetric (areaScale L) (A0 L) U0 r y j j*field u v B i j:=by
  unfold raised
  simp_rw [inv_diagonal (areaScale L) (A0 L) U0 r y,mul_ite,ite_mul,zero_mul,mul_zero]
  simp
def distinct5(i j k l m:Fin 5):Prop:=
    i≠j∧i≠k∧i≠l∧i≠m∧j≠k∧j≠l∧j≠m∧k≠l∧k≠m∧l≠m
instance (i j k l m:Fin 5):Decidable (distinct5 i j k l m):=by unfold distinct5;infer_instance
def invCount(i j:Fin 5):ℕ:=if j < i then 1 else 0
def sign5(i j k l m:Fin 5):ℝ:=
    if distinct5 i j k l m then (-1)^
      (invCount i j+invCount i k+invCount i l+invCount i m+
       invCount j k+invCount j l+invCount j m+invCount k l+invCount k m+invCount l m) else 0
def hodge(L r y u v B:ℝ)(i j k:Fin 5):ℝ:=
    volumeDensity (areaScale L) (A0 L) U0 r y/2*
      ∑l:Fin 5,∑m:Fin 5,sign5 i j k l m*raised L r y u v B (ix l) (ix m)
theorem Wpos {L:ℝ}(hl:0<L):0<areaScale L:=by unfold areaScale;positivity
theorem volume_fixed {L y:ℝ}(hl:0<L)(hy:0<y)(r:ℝ):
    volumeDensity (areaScale L) (A0 L) U0 r y=exp (2*A0 L r)*areaScale L/y^2:=by
  rw [actual_volume (Wpos hl) hy]
  simp [U0,area]
theorem actual_hodge_components {L y:ℝ}(hl:0<L)(hy:0<y)(r u v B:ℝ):
    hodge L r y u v B 0 1 2=exp (2*A0 L r)*B*y^2/areaScale L∧
    hodge L r y u v B 1 3 4= -areaScale L/y^2*v∧
    hodge L r y u v B 2 3 4= -areaScale L/y^2*u∧
    hodge L r y u v B 0 1 3=0∧hodge L r y u v B 0 1 4=0∧
    hodge L r y u v B 0 2 3=0∧hodge L r y u v B 0 2 4=0∧
    hodge L r y u v B 0 3 4=0∧hodge L r y u v B 1 2 3=0∧hodge L r y u v B 1 2 4=0:=by
  have W:=Wpos hl
  unfold hodge
  rw [volume_fixed hl hy]
  simp_rw [actual_raised]
  norm_num [Fin.sum_univ_succ,sign5,distinct5,invCount,ix,invMetric,bdiag,hi,field,eps,U0,area]
  <;>repeat' constructor <;>field_simp [W.ne',hy.ne',Real.exp_ne_zero] <;>ring <;> trivial
#print axioms actual_field
#print axioms actual_raised
#print axioms actual_hodge_components
end AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
