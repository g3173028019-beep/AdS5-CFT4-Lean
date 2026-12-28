import AdS5CFT4.Gauge.STUShockPhysical
import AdS5CFT4.Moduli.STUElectric
/-! Three independent physical electric fields, and their scalar kinetic
couplings, are regular in the genuine Kruskal chart. The null shift has
no tangential or densitized normal Maxwell jump for any of them. A
regular scalar depending only on UV has identically zero densitized
normal gradient on the null surface. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUShock
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
variable {Q:Charge}{L h:ℝ}(d:Domain Q L h)
def E(Q:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=ED Q (horizonM Q h) L r i
def Euv(Q:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=E Q L h r i*coef Q L h r/cEF Q r
include d
theorem original_electric_pullback {r:ℝ}(hr:h<r)(i:Fin 3)(t a b A B:ℝ):
    Euv Q L h r i*
      ((-kappa Q L h*Uc (kappa Q L h) (t-tortoise Q L h r)*(A-a*cEF Q r/fEF Q (horizonM Q h) L r))*
       (kappa Q L h*Vc (kappa Q L h) (t+tortoise Q L h r)*(B+b*cEF Q r/fEF Q (horizonM Q h) L r))-
       (-kappa Q L h*Uc (kappa Q L h) (t-tortoise Q L h r)*(B-b*cEF Q r/fEF Q (horizonM Q h) L r))*
       (kappa Q L h*Vc (kappa Q L h) (t+tortoise Q L h r)*(A+a*cEF Q r/fEF Q (horizonM Q h) L r)))=
      E Q L h r i*(a*B-b*A):=by
  let k:=kappa Q L h
  let u:=Uc k (t-tortoise Q L h r)
  let v:=Vc k (t+tortoise Q L h r)
  let f:=fEF Q (horizonM Q h) L r
  let c₀:=cEF Q r
  change E Q L h r i*coef Q L h r/c₀*
    ((-k*u*(A-a*c₀/f))*(k*v*(B+b*c₀/f))-(-k*u*(B-b*c₀/f))*(k*v*(A+a*c₀/f)))=_
  have F:f≠0:=(physical_lapse_pos d hr).ne'
  have C:0<c₀:=by unfold c₀ cEF;positivity [root_pos Q r,d.hp.trans hr]
  calc
    _=E Q L h r i*(2*k^2*(u*v)*coef Q L h r)/f*(a*B-b*A):=by field_simp [F,C.ne'];ring
    _=_:=by rw [show u*v=Z Q L h r from true_UV d hr t];change E Q L h r i*(2*kappa Q L h^2*Z Q L h r*coef Q L h r)/f*(a*B-b*A)=_; 
             rw [(true_chart d hr).2];field_simp [F] <;> rfl
theorem horizon_electric(i:Fin 3):
    Euv Q L h h i= -E Q L h h i/kappa Q L h:=by
  have A:(coef Q L h h)= -cEF Q h/kappa Q L h:=by
    have H: nullCoef d 0= -cEF Q h/kappa Q L h:=(horizon_values d).1
    simpa [nullCoef,radius_horizon] using H
  have C:0<cEF Q h:=by unfold cEF;positivity [d.hp,root_pos Q h]
  unfold Euv
  rw [A]
  field_simp [C.ne',(kappa_pos d.lp d.hp d.qp d.tp).ne'] <;>ring
theorem all_three_Maxwell_junction (g:Fin 3→ℝ):
    ∀ i:Fin 3,
      (∀v w:RNChaos.Vec,v 0=0→w 0=0→
        (∑a:RNChaos.Idx,∑b:RNChaos.Idx,v a*RNChaos.shellField (Euv Q L h h i) g a b*w b)=0) ∧
      ∀j:RNChaos.Idx,
        sqrt (-(RNChaos.shellMetric (nullCoef d 0) (warp d 0) g).det)*
          RNChaos.raisedNormal (nullCoef d 0) (warp d 0) (Euv Q L h h i) g j=
        sqrt (-(RNChaos.shellMetric (nullCoef d 0) (warp d 0) (0:Fin 3→ℝ)).det)*
          RNChaos.raisedNormal (nullCoef d 0) (warp d 0) (Euv Q L h h i) 0 j:=by
  have A:nullCoef d 0≠0:=by
    rw [(horizon_values d).1]
    have C:0<cEF Q h:=by unfold cEF;positivity [d.hp,root_pos Q h]
    exact div_ne_zero (neg_ne_zero.mpr C.ne') (kappa_pos d.lp d.hp d.qp d.tp).ne'
  intro i
  exact RNChaos.actual_Maxwell_junction A _ g
omit d in
theorem actual_scalar_null_normal (A B V derivative:ℝ)(g:Fin 3→ℝ):
    (∑a:RNChaos.Idx,RNChaos.shellInverse A B g 0 a*(if a=0 then V*derivative else 0))=0:=by
  simp [RNChaos.shellInverse,Fin.sum_univ_succ]
#print axioms original_electric_pullback
#print axioms all_three_Maxwell_junction
#print axioms actual_scalar_null_normal
end AdS5CFT4.Gauge.STUShock
