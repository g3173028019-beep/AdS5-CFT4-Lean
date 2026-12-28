import AdS5CFT4.Gauge.STUDCMetric
import AdS5CFT4.Gauge.STUDCKomarCompat
/-! Actual homogeneous spin-two shear in ingoing three-charge STU.
The unperturbed EF base is the independently measured STU metric.
The exact triangular frame dy→dy+H dx is distinct from the prior
stationary spin-one charge DC shear (dy+A_t dt+A_r dr). No lapse
division is needed at the regular horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.VectorKomar
open AdS5CFT4.Gauge.MagneticShear.Connection
abbrev I:=Fin 5
abbrev Mat:=Matrix I I ℝ
def frame(H:ℝ):Mat:=!![1,0,0,0,0;0,1,0,0,0;0,0,1,H,0;0,0,0,1,0;0,0,0,0,1]
def metric(f c x H:ℝ):Mat:=!![-f,c,0,0,0;c,0,0,0,0;0,0,x,x*H,0;0,0,x*H,x*(1+H^2),0;0,0,0,0,x]
def inverse(f c x H:ℝ):Mat:=!![0,1/c,0,0,0;1/c,f/c^2,0,0,0;0,0,(1+H^2)/x,-H/x,0;0,0,-H/x,1/x,0;0,0,0,0,1/x]

theorem original_frame(f c x H:ℝ):metric f c x H=(frame H)ᵀ*STUDC.base f c x*frame H:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [metric,frame,STUDC.base,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply] <;>ring
theorem actual_inverse(f c x H:ℝ)(hc:c≠0)(hx:x≠0):(metric f c x H)⁻¹=inverse f c x H:=by
  apply Matrix.inv_eq_left_inv
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [inverse,metric,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    field_simp [hc,hx] <;>ring
theorem actual_det(f c x H:ℝ):(metric f c x H).det= -c^2*x^3:=by
  have F:(frame H).IsUpperTriangular:=by
    intro i j h;change j < i at h
    fin_cases i <;>fin_cases j <;>norm_num at h <;>norm_num [frame]
  have D:(frame H).det=1:=by rw [Matrix.det_of_isUpperTriangular F];norm_num [Fin.prod_univ_succ,frame]
  rw [original_frame,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,D,STUDC.base_det,mul_one,one_mul]
def volume(c x:ℝ):ℝ:=c*x*sqrt x
theorem actual_volume(f c x H:ℝ)(cp:0<c)(xp:0<x):sqrt (-(metric f c x H).det)=volume c x:=by
  rw [actual_det,show -(-c^2*x^3)=c^2*x^3 by ring]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by unfold volume;positivity)).mpr
  unfold volume
  rw [mul_pow,mul_pow,sq_sqrt xp.le]
  ring

structure Jet where
  f:ℝ
  c:ℝ
  x:ℝ
  H:ℝ
  df:ℝ
  dc:ℝ
  dx:ℝ
  Hv:ℝ
  Hr:ℝ
def firstJet(d:Jet)(a:I):Mat:=
 if a=0 then !![0,0,0,0,0;0,0,0,0,0;0,0,0,d.x*d.Hv,0;0,0,d.x*d.Hv,2*d.x*d.H*d.Hv,0;0,0,0,0,0]
 else if a=1 then !![-d.df,d.dc,0,0,0;d.dc,0,0,0,0;0,0,d.dx,d.dx*d.H+d.x*d.Hr,0;
   0,0,d.dx*d.H+d.x*d.Hr,d.dx*(1+d.H^2)+2*d.x*d.H*d.Hr,0;0,0,0,0,d.dx]
 else 0
def inv(d:Jet):Mat:=inverse d.f d.c d.x d.H
def conn(d:Jet):Conn I:=levi (inv d) (fun a=>firstJet d a)

theorem jet_symm(d:Jet)(a i j:I):firstJet d a i j=firstJet d a j i:=by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>norm_num [firstJet]
theorem inv_symm(d:Jet)(i j:I):inv d i j=inv d j i:=by
  fin_cases i <;>fin_cases j <;>norm_num [inv,inverse]
theorem adapted(d:Jet)(i j:I):firstJet d 2 i j=0:=by simp [firstJet]

theorem measured_vjet(d:Jet){A:ℝ→ℝ}{t:ℝ}(v:A t=d.H)(D:HasDerivAt A d.Hv t)(i j:I):
    HasDerivAt (fun t=>metric d.f d.c d.x (A t) i j) (firstJet d 0 i j) t:=by
  fin_cases i <;>fin_cases j <;>norm_num [metric,firstJet]
  all_goals try exact hasDerivAt_const _ _
  all_goals try exact (D.const_mul d.x)
  apply (((D.pow 2).const_add 1).const_mul d.x).congr_deriv
  rw [v];ring

theorem measured_rjet(d:Jet){F C X A:ℝ→ℝ}{r:ℝ}
    (fv:F r=d.f)(cv:C r=d.c)(xv:X r=d.x)(av:A r=d.H)
    (f:HasDerivAt F d.df r)(c:HasDerivAt C d.dc r)(x:HasDerivAt X d.dx r)(a:HasDerivAt A d.Hr r)(i j:I):
    HasDerivAt (fun r=>metric (F r) (C r) (X r) (A r) i j) (firstJet d 1 i j) r:=by
  fin_cases i <;>fin_cases j <;>norm_num [metric,firstJet]
  all_goals first | exact hasDerivAt_const _ _ | exact f.neg | exact c | exact x | skip
  all_goals try (exact (x.fun_mul a).congr_deriv (by rw [av,xv]))
  convert (x.fun_mul ((a.pow 2).const_add 1)) using 1
  simp only [Pi.pow_apply];rw [av,xv];ring

/-- Actual mixed Killing-current rows, before imposing any matter
equation. Radial derivative of x cancels from the horizontally raised
curl because the sheared fibre one-form is annihilated by inverse base
rows. This calculation is genuinely different from the spin-one DC. -/
def kRows(d:Jet)(a:I):ℝ:=volume d.c d.x*raised (inv d) (fun a=>firstJet d a) 2 a 3

theorem actual_current_table(d:Jet)(cp:0<d.c)(xp:0<d.x)(a:I):
    kRows d a=if a=0 then d.x*sqrt d.x*d.Hr else
      if a=1 then d.x*sqrt d.x*(d.Hv+d.f/d.c*d.Hr) else 0:=by
  fin_cases a <;>norm_num [kRows,volume,raised,exterior,inv,inverse,firstJet,Fin.sum_univ_succ] <;>
    field_simp [cp.ne',xp.ne'] <;>ring

theorem actual_conn_trace(d:Jet)(cp:0<d.c)(xp:0<d.x)(a:I):
    tr (conn d) a=if a=1 then d.dc/d.c+3*d.dx/(2*d.x) else 0:=by
  unfold conn
  rw [STUDC.connection_trace _ _ (inv_symm d) (jet_symm d)]
  fin_cases a <;>norm_num [firstJet,inv,inverse,Fin.sum_univ_succ] <;>
    field_simp [cp.ne',xp.ne'] <;>ring

/-- Three Cartan electric fields have only t/r legs. The actual
trace-reversed scalar radial kinetic and Maxwell electric contractions
in R^x_y vanish; metric-trace potential and Maxwell trace contribute
δ^x_y=0. This uses the canonical STU consistent truncation input. -/
def electric(E:ℝ)(i j:I):ℝ:=if i=0 ∧ j=1 then E else if i=1 ∧ j=0 then -E else 0
def scalarJet(q:ℝ)(i:I):ℝ:=if i=1 then q else 0
theorem actual_matter_mixed(d:Jet)(F K w:Fin 3→ℝ)(P:ℝ):
    (∑j:Fin 3,w j*∑k:I,∑l:I,inv d 3 k*inv d l 0*electric (F j) k l*electric (F j) 2 0)=0 ∧
    (∑j:Fin 3,∑k:I,inv d 3 k*scalarJet (K j) k*scalarJet (K j) 2)=0 ∧
    (∑i:Fin 3,w i*∑j:I,(∑a:I,∑b:I,inv d 3 a*inv d j b*electric (F i) a b)*electric (F i) 2 j)=0:=by
  simp [electric,scalarJet]
#print axioms actual_inverse
#print axioms actual_volume
#print axioms measured_vjet
#print axioms measured_rjet
#print axioms actual_current_table
#print axioms actual_conn_trace
#print axioms actual_matter_mixed
end AdS5CFT4.Gauge.STUTensor
