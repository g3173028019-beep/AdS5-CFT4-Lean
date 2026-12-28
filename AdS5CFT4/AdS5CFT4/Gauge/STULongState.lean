import AdS5CFT4.Gauge.STULongPhysicalMatterODE
/-! The exact closed local radial ODE in fifteen complex data:
three metric values, breathing value/velocity, two independent
Cartan values/velocities, three electric axion values/velocities.
The three algebraic radial metric constraints determine their
derivatives. Gauge-equivalent data are not identified here.
The third scalar equation follows from the physical projective
tracefree source and the true background ΣX_i'=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
abbrev State15:=Fin 15→ℂ
def stateFields(s k:ℂ)(a:State15):FourierFields where
  s:=s
  k:=k
  t:=⟨a 0,0,0⟩
  v:=⟨a 1,0,0⟩
  z:=⟨a 2,0,0⟩
  b:=⟨a 3,a 4,0⟩
  x:=fun i=>if i=0 then ⟨a 5,a 6,0⟩ else if i=1 then ⟨a 7,a 8,0⟩
    else ⟨-a 5-a 7,-a 6-a 8,0⟩
  q:=fun i=>if i=0 then ⟨a 9,a 10,0⟩ else if i=1 then ⟨a 11,a 12,0⟩ else ⟨a 13,a 14,0⟩
def freqPoint(M:Base)(F:FourierFields):ℂ:=F.s^2/(M.A:ℂ)+F.k^2/(M.C:ℂ)
def axForcePoint(M:Base)(P:RadialMatter)(F:FourierFields)(i:N):ℂ:=
  (Y P.B (P.x i):ℂ)/(M.C:ℂ)*
    (2*(P.q i:ℂ)*mom F*(F.q i).val+(P.q i:ℂ)^2*(-4*F.b.val+2*(F.x i).val-F.z.val))
def uForcePoint(P:RadialMatter)(F:FourierFields)(i:N):ℂ:=
  (U P.L P.B (P.x i):ℂ)*(-4*F.b.val-(F.x i).val)
def bForcePoint(M:Base)(P:RadialMatter)(F:FourierFields):ℂ:=
  ∑i:N,(uForcePoint P F i/3-axForcePoint M P F i/6)
def xForcePoint(M:Base)(P:RadialMatter)(F:FourierFields)(i:N):ℂ:=
  projectC (fun j=>axForcePoint M P F j+uForcePoint P F j) i
def bAccelPoint(M:Base)(P:RadialMatter)(F:FourierFields)(d:TripleC)(L:ℝ):ℂ:=
  (M.D:ℂ)*(bForcePoint M P F+freqPoint M F*F.b.val)-(L:ℂ)*F.b.dr-(P.Bp:ℂ)*(d.u+d.w)/2
def xAccelPoint(M:Base)(P:RadialMatter)(F:FourierFields)(d:TripleC)(L:ℝ)(i:N):ℂ:=
  (M.D:ℂ)*(xForcePoint M P F i+freqPoint M F*(F.x i).val)-(L:ℂ)*(F.x i).dr-(P.xp i:ℂ)*(d.u+d.w)/2
def axAccelPoint(M:Base)(P:RadialMatter)(F:FourierFields)(L:ℝ)(i:N):ℂ:=
  (M.D:ℂ)*freqPoint M F*(F.q i).val-(L:ℂ)*(F.q i).dr-
  (M.D:ℂ)*(P.q i:ℂ)*(F.s*F.v.val/((M.A:ℂ)*(M.C:ℂ))+
    mom F/(M.C:ℂ)*((F.t.val+F.z.val)/2-4*F.b.val+2*(F.x i).val-F.z.val))
def stateRHS(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(s k:ℂ)(a:State15):State15:=
  let F:=stateFields s k a
  let d:=solveCon M B s (mom F) (rhsCon M B P F)
  ![d.u,d.v,d.w,F.b.dr,bAccelPoint M P F d L,
    (F.x 0).dr,xAccelPoint M P F d L 0,(F.x 1).dr,xAccelPoint M P F d L 1,
    (F.q 0).dr,axAccelPoint M P F (Lq 0) 0,(F.q 1).dr,axAccelPoint M P F (Lq 1) 1,
    (F.q 2).dr,axAccelPoint M P F (Lq 2) 2]
theorem state_trace(s k:ℂ)(a:State15):
    (∑i:N,((stateFields s k a).x i).val)=0∧(∑i:N,((stateFields s k a).x i).dr)=0:=by
  norm_num [stateFields,Fin.sum_univ_three] <;>ring
theorem projectC_trace(v:N→ℂ):∑i:N,projectC v i=0:=by
  norm_num [projectC,Fin.sum_univ_three];ring
theorem actual_XD_trace(Q:Charge)(r:ℝ):∑i:N,XD Q i r=0:=by
  norm_num [XD,c,w,Fin.sum_univ_three];ring
theorem dependent_accel(M:Base)(P:RadialMatter)(s k:ℂ)(a:State15)(d:TripleC)(L:ℝ)
    (X:∑i:N,P.xp i=0):
    xAccelPoint M P (stateFields s k a) d L 2= -xAccelPoint M P (stateFields s k a) d L 0-xAccelPoint M P (stateFields s k a) d L 1:=by
  have F:=state_trace s k a
  have Q:=projectC_trace (fun j=>axForcePoint M P (stateFields s k a) j+uForcePoint P (stateFields s k a) j)
  have C: (∑i:N,(P.xp i:ℂ))=0:=by exact_mod_cast X
  unfold xAccelPoint
  simp only [Fin.sum_univ_three] at F Q C
  change xForcePoint M P (stateFields s k a) 0+xForcePoint M P (stateFields s k a) 1+
    xForcePoint M P (stateFields s k a) 2=0 at Q
  linear_combination (M.D:ℂ)*Q+(M.D:ℂ)*freqPoint M (stateFields s k a)*F.1-(L:ℂ)*F.2-(d.u+d.w)/2*C
#print axioms dependent_accel
end AdS5CFT4.Gauge.STULongDual
