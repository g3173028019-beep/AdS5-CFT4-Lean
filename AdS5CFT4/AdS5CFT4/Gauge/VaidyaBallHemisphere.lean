import AdS5CFT4.Gauge.VaidyaNullDust
import AdS5CFT4.Gauge.ThermalBallPolar
/-! The true 5d EF metric pulled back to the vacuum ball embedding
on a homogeneous time slice: external radius R ang(t), Poincare depth
R t, ingoing time tb−R t. The angular basis consists of actual local
sphere-coordinate derivatives at a pole; rotational symmetry extends
the density over the unit S². A general homogeneous mass M(v) is
allowed, including the eventual sharp shell. This is a fixed
embedding response; deforming the extremal family requires separate
stationarity/regularity input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Ball
open Real Set Matrix AdS5CFT4.Moduli.Black Ix
open AdS5CFT4.Gauge.ThermalBall
open AdS5CFT4.Gauge.Vaidya
def vCoord (tb R t:ℝ):ℝ:=tb-R*t
def bulkR (L R t:ℝ):ℝ:=L^2/(R*t)
def ballR (R t:ℝ):ℝ:=R*ang t
def embed (L tb R t u w:ℝ):Ix→ℝ
  | v=>vCoord tb R t
  | Ix.r=>bulkR L R t
  | x i=>if i=0 then ballR R t*sqrt (1-u^2-w^2) else if i=1 then ballR R t*u else ballR R t*w
def actualTangent (L tb R t:ℝ) (i:Fin 3) (a:Ix):ℝ:=
  deriv (fun s=>embed L tb R (t+(if i=0 then s else 0))
    (if i=1 then s else 0) (if i=2 then s else 0) a) 0
def jets (L R t:ℝ) (i:Fin 3) (a:Ix):ℝ:=match a with
  | v=>if i=0 then -R else 0
  | Ix.r=>if i=0 then -L^2/(R*t^2) else 0
  | x j=>if i=0 then (if j=0 then -R*t/ang t else 0) else if i=j then ballR R t else 0
theorem bulkR_jet {L R t:ℝ} (rp:0<R) (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (bulkR L R) (-L^2/(R*t^2)) t:=by
  unfold bulkR
  apply ((hasDerivAt_const t (L^2)).fun_div ((hasDerivAt_id' t).const_mul R)
    (mul_ne_zero rp.ne' ht.1.ne')).congr_deriv
  simp only [one_mul,zero_mul,zero_sub]
  field_simp [rp.ne',ht.1.ne'] <;> ring
theorem ballR_jet {R t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (ballR R) (-R*t/ang t) t:=by
  unfold ballR
  convert (ang_jet ht).const_mul R using 1 <;> ring
theorem angular_x0_jet:HasDerivAt (fun s:ℝ=>sqrt (1-s^2)) 0 0:=by
  have D:=((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).sqrt (by norm_num :1-(0:ℝ)^2≠0)
  norm_num at D ⊢
  exact D
theorem original_jets {L tb R t:ℝ} (rp:0<R) (ht:t∈Ioo (0:ℝ) 1) (i:Fin 3) (a:Ix):
    actualTangent L tb R t i a=jets L R t i a:=by
  have V:HasDerivAt (fun s:ℝ=>vCoord tb R (t+s)) (-R) 0:=by
    unfold vCoord
    convert (((hasDerivAt_id' (0:ℝ)).const_add t).const_mul R).const_sub tb using 1 <;>ring
  have U:deriv (fun s:ℝ=>bulkR L R (t+s)) 0= -L^2/(R*t^2):=by
    have H:=(bulkR_jet (L:=L) rp ht).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)
    simpa [Function.comp_def] using H.deriv
  have D:deriv (fun s:ℝ=>ballR R (t+s)) 0= -R*t/ang t:=by
    have H:=(ballR_jet (R:=R) ht).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)
    simpa [Function.comp_def] using H.deriv
  have A:deriv (fun s:ℝ=>ballR R t*sqrt (1-s^2)) 0=0:=by simpa using (angular_x0_jet.const_mul (ballR R t)).deriv
  have B:deriv (fun s:ℝ=>ballR R t*sqrt (1-0^2-s^2)) 0=0:=by simpa using A
  have C:deriv (fun s:ℝ=>ballR R t*s) 0=ballR R t:=by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (ballR R t)).deriv
  cases a with
  | v=>fin_cases i <;>norm_num [actualTangent,embed,jets,V.deriv,deriv_const]
  | r=>fin_cases i <;>norm_num [actualTangent,embed,jets,U,deriv_const]
  | x j=>fin_cases i <;>fin_cases j <;>norm_num [actualTangent,embed,jets,D,A,B,C,deriv_const]
def gram (L tb R t:ℝ) (mass:ℝ→ℝ) (i j:Fin 3):ℝ:=
  pair (dynamicMetric L mass (vCoord tb R t) (bulkR L R t)) (actualTangent L tb R t i) (actualTangent L tb R t j)
def dimensionless (L tb R t:ℝ) (mass:ℝ→ℝ):ℝ:=R^4/L^8*mass (vCoord tb R t)
def q (L tb R t:ℝ) (mass:ℝ→ℝ):ℝ:=1+(ang t)^2*t^4*dimensionless L tb R t mass
def gramTable (L tb R t:ℝ) (mass:ℝ→ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  Matrix.diagonal ![L^2/t^2/(ang t)^2*q L tb R t mass,L^2/t^2*(ang t)^2,L^2/t^2*(ang t)^2]
theorem actual_gram {L tb R t:ℝ} (lp:0<L) (rp:0<R) (ht:t∈Ioo (0:ℝ) 1) (mass:ℝ→ℝ):
    (fun i j=>gram L tb R t mass i j:Matrix (Fin 3) (Fin 3) ℝ)=gramTable L tb R t mass:=by
  have a0:ang t≠0:=(ang_pos ht).ne'
  have a2:=ang_sq ht
  funext i j
  unfold gram
  have H:actualTangent L tb R t=jets L R t:=by funext k a;exact original_jets rp ht k a
  rw [H]
  fin_cases i <;>fin_cases j <;>
    norm_num [pair,sum5,dynamicMetric,metric,jets,gramTable,bulkR,ballR,f,q,dimensionless,Fin.sum_univ_three]
  all_goals try (field_simp [lp.ne',rp.ne',ht.1.ne',a0] <;>ring)
  all_goals try linear_combination -a2 * (L^2 * R^4 * t^4)
  all_goals try (rw [show t^2=1-(ang t)^2 by linarith] <;> ring)
theorem physical_density {L tb R t:ℝ} (lp:0<L) (rp:0<R) (ht:t∈Ioo (0:ℝ) 1)
    (mass:ℝ→ℝ) (hq:0≤q L tb R t mass):
    sqrt (Matrix.det (fun i j=>gram L tb R t mass i j:Matrix (Fin 3) (Fin 3) ℝ))=
      L^3*angularWeight t*sqrt (q L tb R t mass):=by
  rw [actual_gram lp rp ht mass,gramTable,Matrix.det_diagonal,Fin.prod_univ_three]
  norm_num
  unfold angularWeight
  apply (sqrt_eq_iff_eq_sq (by positivity [(ang_pos ht).le,ht.1]) (by positivity [(ang_pos ht).le,ht.1])).mpr
  rw [mul_pow,mul_pow,sq_sqrt hq]
  field_simp [ht.1.ne',(ang_pos ht).ne'] <;>ring
#print axioms original_jets
#print axioms physical_density
end AdS5CFT4.Gauge.Vaidya.Ball

