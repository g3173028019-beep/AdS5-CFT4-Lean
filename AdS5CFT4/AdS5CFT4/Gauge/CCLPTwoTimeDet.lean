import AdS5CFT4.Gauge.CCLPTwoArea
/-! True time/azimuth determinant derived by diagonal-plus-rank-two
update from original CCLP metric (not assuming the quoted determinant).
Used for the actual two-spin surface-gravity normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Matrix Finset
open AdS5CFT4.Gauge.CCLP (rho dTheta shapeF gcomp)
open AdS5CFT4.SUSY.IndexHorizon
open scoped BigOperators
abbrev Vec:=Fin 3→ℝ
def weightedPair(g e n:Vec):ℝ:=∑i:Fin 3,e i*n i/g i
def rankUpdate(g e n:Vec)(f qv:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=> (if i=j then g i else 0)+f*e i*e j-qv*(n i*e j+e i*n j)

theorem actual_rank_two_det (g e n:Vec)(f qv:ℝ)(nz:∀i,g i≠0):
    (rankUpdate g e n f qv).det=g 0*g 1*g 2*(1+f*weightedPair g e e-
      2*qv*weightedPair g e n-qv^2*(weightedPair g e e*weightedPair g n n-(weightedPair g e n)^2)):=by
  rw [Matrix.det_fin_three]
  norm_num [rankUpdate,weightedPair,Fin.sum_univ_succ]
  field_simp [nz 0,nz 1,nz 2]
  ring

def basis (c d x s:ℝ):Vec:=![-dTheta c d s*(1+x)/(X c*X d),(x+c^2)*s/X c,(x+d^2)*(1-s)/X d]
def ef (c d s:ℝ):Vec:=![dTheta c d s/(X c*X d),-c*s/X c,-d*(1-s)/X d]
def nf (c d s:ℝ):Vec:=![0,d*s,c*(1-s)]
def timeBlock(c d qv mv x s:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>gcomp c d mv qv x s (![0,2,3] i) (![0,2,3] j)

theorem actual_time_block {c d qv mv x s:ℝ}:
    timeBlock c d qv mv x s=
      rankUpdate (basis c d x s) (ef c d s) (nf c d s)
        (shapeF c d mv qv x s/(rho c d x s)^2) (qv/rho c d x s):=by
  ext i j
  unfold timeBlock gcomp AdS5CFT4.Gauge.CCLP.tangentMetric AdS5CFT4.Gauge.CCLP.nu
    AdS5CFT4.Gauge.CCLP.omega AdS5CFT4.Gauge.CCLP.electricForm rankUpdate
  fin_cases i <;> fin_cases j <;> norm_num [AdS5CFT4.Gauge.CCLP.unit,AdS5CFT4.Gauge.CCLP.omega,basis,ef,nf,AdS5CFT4.Gauge.CCLP.xi,X]
  all_goals ring

def H(c d x:ℝ):ℝ:=(x+c^2)*(x+d^2)
def UU(c d x s:ℝ):ℝ:= -x*rho c d x s/(H c d x*(1+x))
def VV(c d x s:ℝ):ℝ:= -c*d*rho c d x s/H c d x
def UV2(c d x s:ℝ):ℝ:= -(rho c d x s-x)*rho c d x s/(H c d x*(1+x))

theorem basis_nz {c d x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)(xp:0<x)(sp:0<s)(su:s<1):
    ∀i,basis c d x s i≠0:=by
  have C:=Xpos cp cu
  have D:=Xpos dp du
  have Δ:=AdS5CFT4.Gauge.CCLP.dtheta_pos C D sp.le su.le
  have A:x+c^2≠0:=by positivity
  have B:x+d^2≠0:=by positivity
  have E:1+x≠0:=by positivity
  have T:1-s≠0:=by linarith
  intro i
  fin_cases i <;> norm_num [basis,Δ.ne',C.ne',D.ne',A,B,E,sp.ne',T]

theorem actual_contractions {c d x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(sp:0<s)(su:s<1):
    weightedPair (basis c d x s) (ef c d s) (ef c d s)=UU c d x s ∧
    weightedPair (basis c d x s) (ef c d s) (nf c d s)=VV c d x s ∧
    UU c d x s*weightedPair (basis c d x s) (nf c d s) (nf c d s)-(VV c d x s)^2=UV2 c d x s:=by
  have C:=Xpos cp cu
  have D:=Xpos dp du
  have Δ:=AdS5CFT4.Gauge.CCLP.dtheta_pos C D sp.le su.le
  have T:1-s≠0:=by linarith
  have A:x+c^2≠0:=by positivity
  have B:x+d^2≠0:=by positivity
  have E:1+x≠0:=by positivity
  constructor
  · norm_num [weightedPair,basis,ef,Fin.sum_univ_succ,UU,H]
    field_simp [C.ne',D.ne',Δ.ne',T,A,B,E,sp.ne']
    simp only [X,Xi,rho,dTheta]
    ring
  constructor
  · norm_num [weightedPair,basis,ef,nf,Fin.sum_univ_succ,VV,H]
    field_simp [C.ne',D.ne',Δ.ne',T,A,B,E,sp.ne']
    simp only [X,Xi,rho]
    ring
  · norm_num [weightedPair,basis,nf,Fin.sum_univ_succ,UU,VV,UV2,H]
    field_simp [C.ne',D.ne',Δ.ne',T,A,B,E,sp.ne']
    simp only [X,Xi,rho]
    ring

theorem actual_time_det {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(sp:0<s)(su:s<1):
    (timeBlock c d qv mv x s).det= -radial c d qv mv x*dTheta c d s*s*(1-s)/(X c^2*X d^2):=by
  have C:=Xpos cp cu
  have D:=Xpos dp du
  have R:=AdS5CFT4.Gauge.CCLP.rho_pos (a:=c) (b:=d) xp sp.le su.le
  have Δ:=AdS5CFT4.Gauge.CCLP.dtheta_pos C D sp.le su.le
  have A:x+c^2≠0:=by positivity
  have B:x+d^2≠0:=by positivity
  have E:1+x≠0:=by positivity
  obtain ⟨U,V,W⟩:=actual_contractions cp cu dp du xp sp su
  rw [actual_time_block,actual_rank_two_det _ _ _ _ _ (basis_nz cp cu dp du xp sp su),U,V,W]
  norm_num [basis,UU,VV,UV2,H]
  field_simp [C.ne',D.ne',R.ne',A,B,E]
  simp only [shapeF,radial,rho,dTheta,X,Xi]
  ring

#print axioms actual_rank_two_det
#print axioms actual_time_block
#print axioms actual_time_det
end AdS5CFT4.Gauge.CCLPTwoFixed
