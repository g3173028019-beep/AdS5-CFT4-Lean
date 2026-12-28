import AdS5CFT4.Gauge.MagneticShearJet
/-! # Sparse contractions of the actual magnetic metric connection
The constant-shape subtraction is carried out *after* evaluating the
unrestricted connection. The H Hᵣ² and H Hₜ² terms cancel in the mixed
quadratic Ricci contraction; the time dependence is not dropped. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open VectorKomar
open scoped Matrix
def no:J→Fin 5 | none=>4 | some i=>i.castSucc
def Y (d:Jet) (i j:J):ℝ:=
  ![![0,0,d.v*d.q^2/(2*d.n^2),0,0],
    ![0,0,-d.q*(2*d.H*d.qr+d.r*d.q)/2,0,-d.q*d.qr],
    ![d.v*d.q^2/(2*d.w^2),d.r*d.q^2/(2*d.w^2),0,0,0],
    ![0,0,0,0,0],
    ![-d.H*d.v*d.q^2/(2*d.w^2),d.qr/d.q-d.H*d.r*d.q^2/(2*d.w^2),0,0,0]] (no i) (no j)
def X (d:Jet) (i j:J):ℝ:=
  ![![0,0,d.H*d.v*d.q^2/(2*d.n^2),0,d.v*d.q^2/(2*d.n^2)],
    ![0,0,-(d.H*d.r*d.q^2+2*d.w*d.wr)/2,0,-d.r*d.q^2/2],
    ![0,d.wr/d.w,0,0,0],
    ![0,0,0,0,0],
    ![d.v/2,d.r/2-d.H*d.wr/d.w,0,0,0]] (no i) (no j)
def traceR (d:Jet):=d.nr/d.n+d.wr/d.w+d.pr/d.p+d.qr/d.q

set_option maxHeartbeats 950000 in
theorem connection_pairs {d:Jet} (n:d.n≠0) (w:d.w≠0) (p:d.p≠0) (q:d.q≠0) (i j:J):
    conn d i j none=Y d i j ∧ conn d i j shear-d.H*conn d i j none=X d i j:=by
  rcases i with _|i <;> rcases j with _|j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [conn,Connection.levi,JG,inverse,baseInv,low,dg,dBase,inc,dtheta,prTwo,θ,basisV,time,rad,shear,
    Fintype.sum_option,Fin.sum_univ_four,X,Y,no] <;>
    first | constructor <;> field_simp [n,w,p,q] <;> ring | field_simp [n,w,p,q] <;> ring

set_option maxHeartbeats 850000 in
theorem trace_connection {d:Jet} (n:d.n≠0) (w:d.w≠0) (p:d.p≠0) (q:d.q≠0) (a:J):
    tr (conn d) a=if a=rad then traceR d else 0:=by
  rcases a with _|a;all_goals try fin_cases a
  all_goals norm_num [tr,conn,Connection.levi,JG,inverse,baseInv,low,dg,dBase,inc,dtheta,prTwo,θ,basisV,time,rad,shear,
    Fintype.sum_option,Fin.sum_univ_four,traceR] <;> field_simp [n,w,p,q] <;>ring

theorem quadratic {d:Jet} (n:d.n≠0) (w:d.w≠0) (p:d.p≠0) (q:d.q≠0):
    (∑a:J,∑b:J,conn d a b none*(conn d b a shear-d.H*conn d b a none))=
      -d.r*d.q^2*(d.wr/d.w+d.qr/d.q):=by
  simp_rw [(connection_pairs n w p q _ _).2,(connection_pairs n w p q _ _).1]
  norm_num [Fintype.sum_option,Fin.sum_univ_four,X,Y,no];field_simp [n,w,q] <;>ring
#print axioms connection_pairs
#print axioms trace_connection
#print axioms quadratic
end AdS5CFT4.Gauge.MagneticShear
