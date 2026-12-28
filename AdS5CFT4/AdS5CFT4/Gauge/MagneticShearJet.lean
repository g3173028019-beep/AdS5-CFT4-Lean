import AdS5CFT4.Gauge.MagneticShearConnection
/-! # Actual five-metric first jets of the magnetic shear, at arbitrary shape
No series in shear is needed in the mixed equation. In particular it is
not necessary to set H=0 by hand in differentiating the Christoffels. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open VectorKomar
structure Jet where
  n:ℝ
  w:ℝ
  p:ℝ
  q:ℝ
  H:ℝ
  nr:ℝ
  wr:ℝ
  pr:ℝ
  qr:ℝ
  v:ℝ
  r:ℝ

def time:J:=some 0
def rad:J:=some 1
def shear:J:=some 2
def spectator:J:=some 3
def JG (d:Jet):Metric J:=inverse d.n d.w d.p d.q d.H
def dBase (d:Jet) (a:J) (b c:I):ℝ:=if a=rad ∧ b=c then ![-2*d.n*d.nr,0,2*d.w*d.wr,2*d.p*d.pr] b else 0
def inc (d:Jet) (a:J):ℝ:=if a=time then d.v else if a=rad then d.r else 0
def dtheta (d:Jet) (a b:J):ℝ:=if b=shear then inc d a else 0
def dg (d:Jet) (a b c:J):ℝ:=prTwo (dBase d a) b c+
  (if a=rad then 2*d.q*d.qr else 0)*θ (basisV d.H) b*θ (basisV d.H) c+
  d.q^2*(dtheta d a b*θ (basisV d.H) c+θ (basisV d.H) b*dtheta d a c)
def conn (d:Jet):Conn J:=Connection.levi (JG d) (dg d)
theorem adapted (d:Jet):∀i j,dg d none i j=0:=by
  intro i j;rcases i with _|i <;>rcases j with _|j <;>simp [dg,prTwo,dBase,dtheta,inc,rad,time]
theorem symmetric (d:Jet) (i j l:J):dg d i j l=dg d i l j:=by
  have base (b c:I):dBase d i b c=dBase d i c b:=by
    by_cases e:b=c
    · subst c;rfl
    · simp [dBase,e,Ne.symm e]
  have p:prTwo (dBase d i) j l=prTwo (dBase d i) l j:=by cases j <;>cases l <;>simp [prTwo,base]
  unfold dg;rw [p];ring

/-- The actual ordinary radial derivative of every entry of the line element. -/
theorem radial_metric {N W P Q A:ℝ→ℝ} {x:ℝ} (d:Jet)
    (val:N x=d.n ∧ W x=d.w ∧ P x=d.p ∧ Q x=d.q ∧ A x=d.H)
    (n:HasDerivAt N d.nr x) (w:HasDerivAt W d.wr x) (p:HasDerivAt P d.pr x)
    (q:HasDerivAt Q d.qr x) (a:HasDerivAt A d.r x) (i j:J):
    HasDerivAt (fun t=>metric (N t) (W t) (P t) (Q t) (A t) i j) (dg d rad i j) x:=by
  obtain ⟨vn,vw,vp,vq,va⟩:=val
  have L (i:I):HasDerivAt (fun t=>low (N t) (W t) (P t) i) (dBase d rad i i) x:=by
    fin_cases i
    · exact (n.pow 2).neg.congr_deriv (by simp [dBase,vn] <;>ring)
    · simpa [low,dBase] using (hasDerivAt_const x (1:ℝ))
    · exact (w.pow 2).congr_deriv (by simp [dBase,vw] <;>ring)
    · exact (p.pow 2).congr_deriv (by simp [dBase,vp] <;>ring)
  have D (i j:J):HasDerivAt (fun t=>prTwo (baseLow (N t) (W t) (P t)) i j) (prTwo (dBase d rad) i j) x:=by
    rcases i with _|i <;>rcases j with _|j
    all_goals first | exact hasDerivAt_const x 0 | skip
    by_cases s:i=j
    · subst j;simpa [prTwo,baseLow] using L i
    · simpa [prTwo,baseLow,dBase,s] using hasDerivAt_const x (0:ℝ)
  have T (i:J):HasDerivAt (fun t=>θ (basisV (A t)) i) (dtheta d rad i) x:=by
    rcases i with _|i
    · simpa [θ,dtheta,shear] using hasDerivAt_const x (1:ℝ)
    · by_cases s:i=2
      · subst i;simpa [θ,dtheta,basisV,inc,rad,shear,time] using a
      · simpa [θ,basisV,dtheta,shear,s] using hasDerivAt_const x (0:ℝ)
  apply ((D i j).add ((((q.pow 2).mul (T i)).mul (T j)))).congr_deriv
  simp [dg,vq,va];ring

theorem temporal_metric (d:Jet) {A:ℝ→ℝ} {t:ℝ} (val:A t=d.H) (a:HasDerivAt A d.v t) (i j:J):
    HasDerivAt (fun s=>metric d.n d.w d.p d.q (A s) i j) (dg d time i j) t:=by
  have Z (j l:J):prTwo (dBase d time) j l=0:=by cases j <;>cases l <;>simp [prTwo,dBase,time,rad]
  have T(i:J):HasDerivAt (fun s=>θ (basisV (A s)) i) (dtheta d time i) t:=by
    rcases i with _|i
    · simpa [θ,dtheta,shear] using hasDerivAt_const t (1:ℝ)
    · by_cases e:i=2
      · subst i;simpa [θ,basisV,dtheta,shear,inc] using a
      · simpa [θ,basisV,dtheta,shear,e] using hasDerivAt_const t (0:ℝ)
  apply (((hasDerivAt_const t _).add ((((T i).const_mul (d.q^2)).mul (T j))))).congr_deriv
  rw [dg,Z];simp [val,time,rad];ring

theorem original_connection (d:Jet) (D:J→Conn J) (b:J):
    divergence (JG d) (conn d) D none b= -2*∑j,JG d b j*ricci (conn d) D none j:=
  Connection.from_metric_jets _ _ _ none b (symmetric d) (adapted d)
#print axioms radial_metric
#print axioms temporal_metric
#print axioms original_connection
end AdS5CFT4.Gauge.MagneticShear
